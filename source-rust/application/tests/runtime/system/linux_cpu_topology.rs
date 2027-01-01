// Linux GNU integration tests exercising sparse sysfs CPU topology parsing via
// an `LD_PRELOAD` shim and verifying `FilesystemContentRead` ceiling enforcement.
#![cfg(all(target_os = "linux", target_env = "gnu"))]

#[path = "../../support/project.rs"]
mod project;

use std::{fs, process::Command};

#[test]
fn online_threads_on_the_same_core_are_counted_once() {
    let directory = project::stage(
        "linux-core-topology",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/concurrency/wait_wake.omg as wait;
use {omega}/language/core/authority/filesystem_authority.omg as filesystem;
use {omega}/language/core/process/process_exit.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "topology" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 3] = [
        Build::service::<|wait|::WaitWake>(builder), Build::service::<|filesystem|::FilesystemContentRead>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
}"#,
            ),
            (
                "main.omg",
                r#"use {system}/cpu_topology/cpu_topology.omg;
use {omega}/language/core/concurrency/wait_wake.omg as wait;
use {omega}/language/core/authority/filesystem_authority.omg as filesystem;
use {omega}/language/core/process/process_exit.omg;
public machine main() reaches |wait|::WaitWake + |filesystem|::FilesystemContentRead + |process_exit|::ProcessExit crashes? Trap crashes? Abort {
    let topology: |cpu_topology|::CpuTopology = |cpu_topology|::query();
    transition topology.logical_cores == 4u64 && topology.physical_cores <= 4u64 {
        true -> finish(topology.physical_cores as i32),
        _ -> wrong()
    }
    machine finish(count: i32) reaches |process_exit|::ProcessExit { |process_exit|::ProcessExit::exit_process(count); }
    machine wrong() crashes Trap { crash Trap; }
}"#,
            ),
            (
                "host.c",
                r#"#define _GNU_SOURCE
#include <fcntl.h>
#include <string.h>
#include <unistd.h>
long sysconf(int key) { return key == _SC_NPROCESSORS_ONLN ? 4 : -1; }
int __open_2(const char *path, int flags) {
    static const char root[] = "/sys/devices/system/cpu/";
    if (strncmp(path, root, sizeof root - 1) || flags != (O_RDONLY | O_CLOEXEC)) return -1;
    return openat(AT_FDCWD, path + sizeof root - 1, flags);
}
"#,
            ),
            ("online", "1-2,8,12\n"),
            ("cpu1/topology/thread_siblings_list", "1,8\n"),
            ("cpu2/topology/thread_siblings_list", "2,12\n"),
            ("cpu8/topology/thread_siblings_list", "1,8\n"),
            ("cpu12/topology/thread_siblings_list", "2,12\n"),
        ],
    );
    let directory = directory.path();
    let built = project::omega(directory, &["build", "--build-dir", "out", "build.omg"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    // We compile a tiny `LD_PRELOAD` shim that intercepts `sysconf` and
    // `__open_2` under `/sys/devices/system/cpu/` so we can feed synthetic
    // sparse/truncated sibling topologies regardless of the host machine's cores.
    let shim = directory.join("host.so");
    let compiled = Command::new("cc")
        .current_dir(directory)
        .args(["-fPIC", "-shared", "host.c", "-o"])
        .arg(&shim)
        .output()
        .unwrap();
    assert!(
        compiled.status.success(),
        "{}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    let query = || {
        Command::new(directory.join("out/topology"))
            .current_dir(directory)
            .env("LD_PRELOAD", &shim)
            .status()
            .unwrap()
            .code()
    };
    assert_eq!(query(), Some(2));
    // Three threads share a core whose first sibling is offline; the fourth
    // thread is the only online member of the other core.
    for cpu in [1, 2, 8] {
        fs::write(
            directory.join(format!("cpu{cpu}/topology/thread_siblings_list")),
            "0-2,8\n",
        )
        .unwrap();
    }
    fs::write(
        directory.join("cpu12/topology/thread_siblings_list"),
        "12\n",
    )
    .unwrap();
    assert_eq!(query(), Some(2));
    let siblings = directory.join("cpu8/topology/thread_siblings_list");
    fs::write(&siblings, "0-2,8").unwrap();
    assert_eq!(
        query(),
        Some(4),
        "a truncated sibling list uses the fallback"
    );
    fs::remove_file(siblings).unwrap();
    assert_eq!(
        query(),
        Some(4),
        "a partial snapshot uses the documented fallback"
    );
}

#[test]
fn linux_topology_requires_filesystem_content_read_in_the_package_ceiling() {
    let directory = project::stage(
        "topology-reach",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/concurrency/wait_wake.omg as wait;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "topology_reach" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [Build::service::<|wait|::WaitWake>(builder)];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#,
            ),
            (
                "main.omg",
                r#"use {system}/cpu_topology/cpu_topology.omg;
use {omega}/language/core/concurrency/wait_wake.omg as wait;
use {omega}/language/core/authority/filesystem_authority.omg as filesystem;
public machine main() reaches |wait|::WaitWake + |filesystem|::FilesystemContentRead crashes? Trap crashes? Abort {
    _ = |cpu_topology|::physical_core_count();
}"#,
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
        "the dependency silently read sysfs"
    );
    assert!(
        reason.contains("dependency `system` exceeds its reach ceiling")
            && reason.contains("FilesystemContentRead"),
        "{reason}"
    );
}
