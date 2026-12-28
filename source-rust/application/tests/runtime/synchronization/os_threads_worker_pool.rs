// End-to-end native and Psi tests for OS thread providers, `WaitWake`,
// `WorkerPool`, `StripPool`, P/E CPU topology, and QoS hints in `source/library/system/`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

struct TempDir(
    PathBuf, // Scratch directory removed on drop; unique per PID + atomic counter.
);

impl TempDir {
    fn new(prefix: &str) -> Self {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let directory = std::env::temp_dir().join(format!("{prefix}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&directory);
        fs::create_dir_all(&directory).unwrap();
        Self(directory)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("source-rust directory")
        .parent()
        .expect("repository root")
        .to_path_buf()
}

fn write_worker_pool_project(directory: &std::path::Path) {
    fs::write(
        directory.join("main.omg"),
        r#"use {system}/worker_pool/worker_pool.omg as worker_pool;
use {system}/worker_pool/worker_pool_state.omg as pool_state;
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
"#,
    )
    .unwrap();

    fs::write(
        directory.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "worker_pool_test" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let system_reach: [BoundaryServiceReference; 1] = [
        Build::service::<|core_wait|::WaitWake>(plan)
    ];
    _ = |dependency|::add(plan, system, @system_reach[..]);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
}

#[test]
fn worker_pool_builds_across_hosted_targets_and_runs_natively_on_host() {
    let scratch = TempDir::new("omega_worker_pool_test");
    let application_directory = scratch.path().join("app");
    fs::create_dir(&application_directory).unwrap();
    write_worker_pool_project(&application_directory);

    let library_root = workspace_root().join("source").join("library");
    let build_target = |target: &str| {
        let output_directory = scratch.path().join(format!("out_{target}"));
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(&application_directory)
            .env("OMEGA_LIBRARY_ROOT", &library_root)
            .env_remove("OMEGA_HOST_PACKAGE_LOCK")
            .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
            .stdin(Stdio::null())
            .args([
                "build",
                "--target",
                target,
                "--build-dir",
                output_directory.to_str().unwrap(),
                "build.omg",
            ])
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "native build failed for {target}:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        output_directory
    };

    for target in [
        "windows_x86_64",
        "windows_arm64",
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
    ] {
        let output_directory = build_target(target);
        let executable_name = if target.starts_with("windows") {
            "worker_pool_test.exe"
        } else {
            "worker_pool_test"
        };
        let executable_path = output_directory.join(executable_name);
        assert!(
            executable_path.is_file(),
            "missing published native executable for {target}: {}",
            executable_path.display()
        );

        let is_current_host = (cfg!(all(target_os = "windows", target_arch = "x86_64"))
            && target == "windows_x86_64")
            || (cfg!(all(target_os = "windows", target_arch = "aarch64"))
                && target == "windows_arm64")
            || (cfg!(all(target_os = "linux", target_arch = "x86_64")) && target == "linux_x86_64")
            || (cfg!(all(target_os = "linux", target_arch = "aarch64")) && target == "linux_arm64")
            || (cfg!(all(target_os = "macos", target_arch = "aarch64")) && target == "macos_arm64")
            || (cfg!(all(target_os = "macos", target_arch = "x86_64")) && target == "macos_x86_64");

        if is_current_host {
            for iteration in 1..=10 {
                let run = Command::new(&executable_path)
                    .stdin(Stdio::null())
                    .output()
                    .unwrap();
                assert!(
                    run.status.success(),
                    "native WorkerPool execution failed on {target} (run {iteration}): {run:?}"
                );
            }
        }
    }
}

fn write_strip_pool_project(directory: &std::path::Path) {
    fs::write(
        directory.join("main.omg"),
        r#"use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
use {system}/strip_pool/strip_pool.omg as strip_pool;
use {system}/strip_pool/strip_pool_state.omg as strip_state;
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
"#,
    )
    .unwrap();

    fs::write(
        directory.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
use {system}/strip_pool/strip_pool_state.omg as strip_state;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "strip_pool_test" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let system_reach: [BoundaryServiceReference; 2] = [
        Build::service::<|vm|::OsPageMemory>(plan),
        Build::service::<|core_wait|::WaitWake>(plan)
    ];
    _ = |dependency|::add(plan, system, @system_reach[..]);
    Build::select_provider::<|strip_state|::StripWorkerTask, |app|::TestStripTask>(plan, windows_x86_64);
    Build::select_provider::<|strip_state|::StripWorkerTask, |app|::TestStripTask>(plan, windows_arm64);
    Build::select_provider::<|strip_state|::StripWorkerTask, |app|::TestStripTask>(plan, linux_x86_64);
    Build::select_provider::<|strip_state|::StripWorkerTask, |app|::TestStripTask>(plan, linux_arm64);
    Build::select_provider::<|strip_state|::StripWorkerTask, |app|::TestStripTask>(plan, macos_arm64);
    Build::select_provider::<|strip_state|::StripWorkerTask, |app|::TestStripTask>(plan, macos_x86_64);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
}

#[test]
fn strip_pool_builds_across_hosted_targets_and_runs_natively_on_host() {
    let scratch = TempDir::new("omega_strip_pool_test");
    let application_directory = scratch.path().join("app");
    fs::create_dir(&application_directory).unwrap();
    write_strip_pool_project(&application_directory);

    let library_root = workspace_root().join("source").join("library");
    for target in [
        "windows_x86_64",
        "windows_arm64",
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
    ] {
        let output_directory = scratch.path().join(format!("out_{target}"));
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(&application_directory)
            .env("OMEGA_LIBRARY_ROOT", &library_root)
            .env_remove("OMEGA_HOST_PACKAGE_LOCK")
            .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
            .stdin(Stdio::null())
            .args([
                "build",
                "--target",
                target,
                "--build-dir",
                output_directory.to_str().unwrap(),
                "build.omg",
            ])
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "native StripPool build failed for {target}:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let executable_name = if target.starts_with("windows") {
            "strip_pool_test.exe"
        } else {
            "strip_pool_test"
        };
        let executable_path = output_directory.join(executable_name);
        assert!(
            executable_path.is_file(),
            "missing published native executable for {target}: {}",
            executable_path.display()
        );

        let is_current_host = (cfg!(all(target_os = "windows", target_arch = "x86_64"))
            && target == "windows_x86_64")
            || (cfg!(all(target_os = "windows", target_arch = "aarch64"))
                && target == "windows_arm64")
            || (cfg!(all(target_os = "linux", target_arch = "x86_64")) && target == "linux_x86_64")
            || (cfg!(all(target_os = "linux", target_arch = "aarch64")) && target == "linux_arm64")
            || (cfg!(all(target_os = "macos", target_arch = "aarch64")) && target == "macos_arm64")
            || (cfg!(all(target_os = "macos", target_arch = "x86_64")) && target == "macos_x86_64");

        if is_current_host {
            for iteration in 1..=5 {
                let run = Command::new(&executable_path)
                    .stdin(Stdio::null())
                    .output()
                    .unwrap();
                assert!(
                    run.status.success(),
                    "native StripPool execution failed on {target} (run {iteration}): {run:?}"
                );
            }
        }
    }
}

fn write_pe_topology_qos_project(directory: &std::path::Path) {
    fs::write(
        directory.join("main.omg"),
        r#"use {system}/console/console.omg as console;
use {system}/cpu_topology/cpu_topology.omg as cpu_topology;
use {system}/thread/thread.omg as thread;
use {system}/worker_pool/worker_pool.omg as worker_pool;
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
"#,
    )
    .unwrap();

    fs::write(
        directory.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/filesystem_authority.omg as filesystem;
use {omega}/language/core/authority/process_authority.omg as process;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "pe_topology_qos_test" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let system_reach: [BoundaryServiceReference; 3] = [
        Build::service::<|core_wait|::WaitWake>(plan),
        Build::service::<|filesystem|::FilesystemContentRead>(plan),
        Build::service::<|process|::StandardOutput>(plan)
    ];
    _ = |dependency|::add(plan, system, @system_reach[..]);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
}

#[test]
fn cpu_topology_pe_cores_and_qos_hint_build_across_hosted_targets_and_run_on_host() {
    let scratch = TempDir::new("omega_pe_topology_qos_test");
    let application_directory = scratch.path().join("app");
    fs::create_dir(&application_directory).unwrap();
    write_pe_topology_qos_project(&application_directory);

    let library_root = workspace_root().join("source").join("library");
    for target in [
        "windows_x86_64",
        "windows_arm64",
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
    ] {
        let output_directory = scratch.path().join(format!("out_{target}"));
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(&application_directory)
            .env("OMEGA_LIBRARY_ROOT", &library_root)
            .env_remove("OMEGA_HOST_PACKAGE_LOCK")
            .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
            .stdin(Stdio::null())
            .args([
                "build",
                "--target",
                target,
                "--build-dir",
                output_directory.to_str().unwrap(),
                "build.omg",
            ])
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "native P/E topology + QoS build failed for {target}:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let executable_name = if target.starts_with("windows") {
            "pe_topology_qos_test.exe"
        } else {
            "pe_topology_qos_test"
        };
        let executable_path = output_directory.join(executable_name);
        assert!(
            executable_path.is_file(),
            "missing published native executable for {target}: {}",
            executable_path.display()
        );

        let is_current_host = (cfg!(all(target_os = "windows", target_arch = "x86_64"))
            && target == "windows_x86_64")
            || (cfg!(all(target_os = "windows", target_arch = "aarch64"))
                && target == "windows_arm64")
            || (cfg!(all(target_os = "linux", target_arch = "x86_64")) && target == "linux_x86_64")
            || (cfg!(all(target_os = "linux", target_arch = "aarch64")) && target == "linux_arm64")
            || (cfg!(all(target_os = "macos", target_arch = "aarch64")) && target == "macos_arm64")
            || (cfg!(all(target_os = "macos", target_arch = "x86_64")) && target == "macos_x86_64");

        if is_current_host {
            let run = Command::new(&executable_path)
                .stdin(Stdio::null())
                .output()
                .unwrap();
            assert!(
                run.status.success(),
                "native P/E topology + QoS execution failed on {target}: {run:?}"
            );
            let stdout = String::from_utf8_lossy(&run.stdout);
            eprintln!("[{target}] native stdout: {}", stdout.trim());
            assert!(
                stdout.starts_with("perf="),
                "unexpected native stdout on {target}: {stdout:?}"
            );

            // Verify Psi execution agrees with native on the current host.
            let mut psi_args = vec!["run", "--target", target];
            #[cfg(target_os = "linux")]
            if target.starts_with("linux")
                && std::path::Path::new("/sys/devices/system/cpu").is_dir()
            {
                psi_args.extend([
                    "--run-directories-readonly",
                    "/sys/devices/system/cpu::/sys/devices/system/cpu",
                ]);
            }
            psi_args.push("build.omg");
            let psi = Command::new(env!("CARGO_BIN_EXE_omega"))
                .current_dir(&application_directory)
                .env("OMEGA_LIBRARY_ROOT", &library_root)
                .env_remove("OMEGA_HOST_PACKAGE_LOCK")
                .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
                .stdin(Stdio::null())
                .args(&psi_args)
                .output()
                .unwrap();
            assert!(
                psi.status.success(),
                "Psi P/E topology + QoS execution failed on {target}:\n{}\n{}",
                String::from_utf8_lossy(&psi.stdout),
                String::from_utf8_lossy(&psi.stderr)
            );
            assert_eq!(
                String::from_utf8_lossy(&psi.stdout),
                stdout,
                "native/Psi stdout mismatch on {target}"
            );
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn resident_slice_dispatch_agrees_with_the_psi_matrix_vector_fixture() {
    let scratch = TempDir::new("omega_scoped_slice_dispatch");
    let application = scratch.path().join("app");
    let destination = scratch.path().join("out");
    fs::create_dir(&application).unwrap();
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/synchronization/positive/scoped_slice_dispatch");
    for name in ["build.omg", "main.omg"] {
        fs::copy(fixture.join(name), application.join(name)).unwrap();
    }
    let comparison = Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(&application)
        .env(
            "OMEGA_LIBRARY_ROOT",
            workspace_root().join("source/library"),
        )
        .env_remove("OMEGA_HOST_PACKAGE_LOCK")
        .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
        .stdin(Stdio::null())
        .args([
            "build",
            "--compare-tests",
            "--target",
            "linux_x86_64",
            "--build-dir",
        ])
        .arg(&destination)
        .arg("build.omg")
        .output()
        .unwrap();
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&comparison.stdout),
        String::from_utf8_lossy(&comparison.stderr)
    );
    assert!(comparison.status.success(), "{report}");
    for name in ["one_shard", "two_shards", "four_shards"] {
        let label = format!("test `{name}` in group");
        assert!(
            report
                .lines()
                .any(|line| line.contains(&label) && line.contains("native/Psi comparison agrees")),
            "{report}"
        );
    }
    let execution = Command::new("timeout")
        .arg("15s")
        .arg(destination.join("scoped_slice_dispatch"))
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        execution.status.success(),
        "resident GEMV dispatch failed: {execution:?}"
    );
}

fn write_byte_slice_shards_project(directory: &std::path::Path) {
    fs::write(
        directory.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
use {omega}/language/core/memory/unsafe.omg as native_borrow;
use {omega}/language/core/process/process_exit.omg as exit_process;
use {system}/worker_pool/worker_pool.omg;
use main.omg as application;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "byte_slice_shards_test" };
    Build::enable_unsafe::<|native_borrow|::RawMemoryRead>(builder);
    Build::enable_unsafe::<|native_borrow|::RawMemoryWrite>(builder);
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 4] = [
        Build::service::<|core_wait|::WaitWake>(builder),
        Build::service::<|native_borrow|::RawMemoryRead>(builder),
        Build::service::<|native_borrow|::RawMemoryWrite>(builder),
        Build::service::<|exit_process|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |application|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |application|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |application|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |application|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |application|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |application|::main);
    Build::select_provider::<|worker_pool|::ByteSliceShardTask, |application|::RowXorShard>(builder, windows_x86_64);
    Build::select_provider::<|worker_pool|::ByteSliceShardTask, |application|::RowXorShard>(builder, windows_arm64);
    Build::select_provider::<|worker_pool|::ByteSliceShardTask, |application|::RowXorShard>(builder, linux_x86_64);
    Build::select_provider::<|worker_pool|::ByteSliceShardTask, |application|::RowXorShard>(builder, linux_arm64);
    Build::select_provider::<|worker_pool|::ByteSliceShardTask, |application|::RowXorShard>(builder, macos_arm64);
    Build::select_provider::<|worker_pool|::ByteSliceShardTask, |application|::RowXorShard>(builder, macos_x86_64);
}
"#,
    )
    .unwrap();

    fs::write(
        directory.join("main.omg"),
        r#"use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
use {omega}/language/core/memory/unsafe.omg as native_borrow;
use {omega}/language/core/process/process_exit.omg as exit_process;
use {system}/worker_pool/worker_pool.omg;
use {system}/worker_pool/worker_pool_state.omg as pool_state;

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
"#,
    )
    .unwrap();
}

#[test]
fn byte_slice_shards_builds_across_hosted_targets_and_runs_natively_on_host() {
    let scratch = TempDir::new("omega_byte_slice_shards_test");
    let application_directory = scratch.path().join("app");
    fs::create_dir(&application_directory).unwrap();
    write_byte_slice_shards_project(&application_directory);

    let library_root = workspace_root().join("source").join("library");
    for target in [
        "windows_x86_64",
        "windows_arm64",
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
    ] {
        let output_directory = scratch.path().join(format!("out_{target}"));
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(&application_directory)
            .env("OMEGA_LIBRARY_ROOT", &library_root)
            .env_remove("OMEGA_HOST_PACKAGE_LOCK")
            .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
            .stdin(Stdio::null())
            .args([
                "build",
                "--target",
                target,
                "--build-dir",
                output_directory.to_str().unwrap(),
                "build.omg",
            ])
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "native build failed for {target}:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let executable_name = if target.starts_with("windows") {
            "byte_slice_shards_test.exe"
        } else {
            "byte_slice_shards_test"
        };
        let executable_path = output_directory.join(executable_name);
        assert!(executable_path.is_file(), "missing exe for {target}");

        let is_current_host = (cfg!(all(target_os = "windows", target_arch = "x86_64"))
            && target == "windows_x86_64")
            || (cfg!(all(target_os = "windows", target_arch = "aarch64"))
                && target == "windows_arm64")
            || (cfg!(all(target_os = "linux", target_arch = "x86_64")) && target == "linux_x86_64")
            || (cfg!(all(target_os = "linux", target_arch = "aarch64")) && target == "linux_arm64")
            || (cfg!(all(target_os = "macos", target_arch = "aarch64")) && target == "macos_arm64")
            || (cfg!(all(target_os = "macos", target_arch = "x86_64")) && target == "macos_x86_64");

        if is_current_host {
            for iteration in 1..=10 {
                let run = Command::new(&executable_path)
                    .stdin(Stdio::null())
                    .output()
                    .unwrap();
                assert!(
                    run.status.success(),
                    "native ByteSliceShardTask execution failed on {target} (run {iteration}): {run:?}"
                );
            }
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn linear_synchronization_primitives() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/synchronization/positive/linear_primitives");
    let source = fs::read_to_string(fixture.join("main.omg")).unwrap();
    let compile = |program: &str, compare: bool| {
        let scratch = TempDir::new("omega_linear_primitives");
        fs::copy(fixture.join("build.omg"), scratch.path().join("build.omg")).unwrap();
        fs::write(scratch.path().join("main.omg"), program).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(scratch.path())
            .env(
                "OMEGA_LIBRARY_ROOT",
                workspace_root().join("source/library"),
            )
            .env_remove("OMEGA_HOST_PACKAGE_LOCK")
            .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
            .stdin(Stdio::null())
            .args([
                "build",
                if compare {
                    "--compare-tests"
                } else {
                    "--tests"
                },
                "--target",
                "linux_x86_64",
                "build.omg",
            ])
            .output()
            .unwrap();
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.status.success(), compare, "{report}");
        if compare {
            let status = Command::new(scratch.path().join("build/linear_primitives"))
                .stdin(Stdio::null())
                .status()
                .unwrap();
            assert!(status.success(), "hosted wait/wake entry failed: {status}");
        }
        report
    };
    let report = compile(&source, true);
    for name in ["round_trip", "communication"] {
        assert!(
            report
                .lines()
                .any(|line| line.contains(&format!("test `{name}` in group"))
                    && line.contains("native/Psi comparison agrees")),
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
        transition move seal {{ |synchronization|::ReleaseSeal::Active {{ debt }} -> {{ let {{ .. }} = move debt; }} }}");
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
        "{erase_rx} let |synchronization|::ChannelReceiver {{ seal, .. }} = move raw_rx;\n        transition move seal {{ |synchronization|::ReceiverCloseSeal::Active {{ debt }} -> {{ let {{ .. }} = move debt; }} }}\n    let closed_empty: |synchronization|::ReceiverCloseOutcome<u64> = |synchronization|::ReceiverCloseOutcome::<u64>::Empty;"
    );
    let report = compile(&source.replacen(close_rx_line, &dismantle_rx, 1), false);
    assert!(
        report.contains("ReceiverCloseSeal") && report.contains("not public"),
        "{report}"
    );
}
