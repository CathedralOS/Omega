//! End-to-end verification of OS thread providers, `WaitWake` / `AtomicWaitWake`
//! providers, and the lock-free `WorkerPool` in `source/library/system/`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("{prefix}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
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

fn write_worker_pool_project(dir: &std::path::Path) {
    fs::write(
        dir.join("main.omg"),
        r#"use {system}/worker_pool.omg as worker_pool;
use {system}/worker_pool_state.omg as pool_state;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;

machine fail() reaches none crashes? Trap {
    crash Trap;
}

public machine main()
reaches |core_wait|::WaitWake
blocks?
terminates?
crashes? Trap crashes? Abort {
    let cpus: u64 = |worker_pool|::hardware_concurrency();
    let probe: u64 = 7u64;
    let mismatch_ok: bool = match blocks? |core_wait|::WaitWake::wait(@probe, 8u64) {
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
        dir.join("build.omg"),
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
    let app_dir = scratch.path().join("app");
    fs::create_dir(&app_dir).unwrap();
    write_worker_pool_project(&app_dir);

    let library_root = workspace_root().join("source").join("library");
    let build_target = |target: &str| {
        let out_dir = scratch.path().join(format!("out_{target}"));
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(&app_dir)
            .env("OMEGA_LIBRARY_ROOT", &library_root)
            .env_remove("OMEGA_HOST_PACKAGE_LOCK")
            .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
            .stdin(Stdio::null())
            .args([
                "build",
                "--target",
                target,
                "--build-dir",
                out_dir.to_str().unwrap(),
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
        out_dir
    };

    for target in [
        "windows_x86_64",
        "windows_arm64",
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
    ] {
        let out_dir = build_target(target);
        let exe_name = if target.starts_with("windows") {
            "omega-program.exe"
        } else {
            "omega-program"
        };
        let exe_path = out_dir.join(exe_name);
        assert!(
            exe_path.is_file(),
            "missing published native executable for {target}: {}",
            exe_path.display()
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
                let run = Command::new(&exe_path)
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
