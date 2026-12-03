//! Exercise the Linux provider against a sparse sysfs CPU list on a host of any size.
#![cfg(all(target_os = "linux", target_env = "gnu"))]

#[path = "support/project.rs"]
mod project;

use std::{fs, process::Command};

#[test]
fn online_threads_on_the_same_core_are_counted_once() {
    let dir = project::stage(
        "linux-core-topology",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/wait_wake.omg as wait;
use {omega}/language/core/process_exit.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "topology" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 2] = [
        Build::service::<|wait|::WaitWake>(builder), Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
}"#,
            ),
            (
                "main.omg",
                r#"use {system}/cpu_topology.omg;
use {omega}/language/core/wait_wake.omg as wait;
use {omega}/language/core/process_exit.omg;
public machine main() reaches |wait|::WaitWake + |process_exit|::ProcessExit crashes? Trap crashes? Abort {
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
#include <stdio.h>
#include <string.h>
#include <unistd.h>
long sysconf(int key) { return key == _SC_NPROCESSORS_ONLN ? 4 : -1; }
FILE *fopen(const char *path, const char *mode) {
    static const char root[] = "/sys/devices/system/cpu/";
    if (strncmp(path, root, sizeof root - 1) || strcmp(mode, "r")) return NULL;
    return fopen64(path + sizeof root - 1, mode);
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
    let dir = dir.path();
    let built = project::omega(dir, &["build", "--build-dir", "out", "build.omg"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let shim = dir.join("host.so");
    let compiled = Command::new("cc")
        .current_dir(dir)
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
        Command::new(dir.join("out/omega-program"))
            .current_dir(dir)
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
            dir.join(format!("cpu{cpu}/topology/thread_siblings_list")),
            "0-2,8\n",
        )
        .unwrap();
    }
    fs::write(dir.join("cpu12/topology/thread_siblings_list"), "12\n").unwrap();
    assert_eq!(query(), Some(2));
    fs::remove_file(dir.join("cpu8/topology/thread_siblings_list")).unwrap();
    assert_eq!(
        query(),
        Some(4),
        "a partial snapshot uses the documented fallback"
    );
}
