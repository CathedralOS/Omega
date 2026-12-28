// Integration tests for delegated child filesystem views (`|dependency|::with_filesystem`), borrowed memory-filesystem lifetimes, concurrent view isolation, and pre-entry missing-binding rejection (`wiki/spec/build/scoped_execution.md`).

#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

fn run_check(directory: &Path, extra_arguments: &[&str]) -> (bool, String) {
    let library = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| support::repository_root().join("source/library"));
    let mut arguments = vec!["--check"];
    arguments.extend_from_slice(extra_arguments);
    arguments.push("build.omg");
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .env("OMEGA_LIBRARY_ROOT", &library)
        .args(&arguments)
        .current_dir(directory)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status.success(), report)
}

/// A helper can create a local memory filesystem, populate it, move an owned
/// read-only view into `|dependency|::with_filesystem`, and return. The child
/// sees only the supplied view (its own package files are absent and writes are
/// denied), while a sibling registered with defaults keeps its own package view.
#[test]
fn helper_transfers_owned_view_and_override_reaches_only_intended_child() {
    let sandbox = TemporaryDirectory::create("delegated-fs-owned-override", false).unwrap();
    let root = sandbox.path();
    let application_directory = root.join("app");
    let firmware = root.join("firmware");
    let sibling = root.join("sibling");
    fs::create_dir_all(&application_directory).unwrap();
    fs::create_dir_all(&firmware).unwrap();
    fs::create_dir_all(&sibling).unwrap();

    fs::write(
        firmware.join("build.omg"),
        r#"use {omega}/build/filesystem.omg as fs;
machine build(plan: @mutable BuildPlan) blocks? {
    mutable buf: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    let loaded: |fs|::IoResult = blocks? |fs|::read_all("expected.sha256", @mutable buf[..], 4u64);
    let hidden: |fs|::IoResult = blocks? |fs|::read_all("build.omg", @mutable buf[..], 1u64);
    let denied: |fs|::UnitResult = blocks? |fs|::write_all("escape.txt", "no");
    transition loaded {
        |fs|::IoResult::Ok { count } -> check_bytes(plan, count, buf[0], hidden, denied),
        |fs|::IoResult::Error { kind } -> fail(plan)
    }
    machine check_bytes(plan: @mutable BuildPlan, count: u64, first: u8, hidden: |fs|::IoResult, denied: |fs|::UnitResult) {
        transition count == 4u64 && first == 79u8 {
            true -> check_hidden(plan, hidden, denied),
            false -> fail(plan)
        }
    }
    machine check_hidden(plan: @mutable BuildPlan, hidden: |fs|::IoResult, denied: |fs|::UnitResult) {
        transition hidden {
            |fs|::IoResult::Error { kind } -> check_hidden_kind(plan, kind, denied),
            |fs|::IoResult::Ok { count } -> fail(plan)
        }
    }
    machine check_hidden_kind(plan: @mutable BuildPlan, kind: |fs|::ErrorKind, denied: |fs|::UnitResult) {
        transition kind {
            |fs|::ErrorKind::NotFound -> check_denied(plan, denied),
            _ -> fail(plan)
        }
    }
    machine check_denied(plan: @mutable BuildPlan, denied: |fs|::UnitResult) {
        transition denied {
            |fs|::UnitResult::Error { kind } -> check_denied_kind(plan, kind),
            |fs|::UnitResult::Ok -> fail(plan)
        }
    }
    machine check_denied_kind(plan: @mutable BuildPlan, kind: |fs|::ErrorKind) {
        transition kind {
            |fs|::ErrorKind::PermissionDenied -> ok(plan),
            _ -> fail(plan)
        }
    }
    machine ok(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "firmware" };
    }
    machine fail(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::InterpretedBuild { entry: "firmware-check-failed.omg" };
    }
}"#,
    )
    .unwrap();
    fs::write(
        firmware.join("main.omg"),
        "public machine ok() -> u32 { 1u32 }",
    )
    .unwrap();

    fs::write(sibling.join("sibling.cfg"), b"S").unwrap();
    fs::write(
        sibling.join("build.omg"),
        r#"use {omega}/build/filesystem.omg as fs;
machine build(plan: @mutable BuildPlan) blocks? {
    mutable buf: [u8; 1] = [0u8];
    let own: |fs|::IoResult = blocks? |fs|::read_all("sibling.cfg", @mutable buf[..], 1u64);
    let foreign: |fs|::IoResult = blocks? |fs|::read_all("expected.sha256", @mutable buf[..], 1u64);
    transition own {
        |fs|::IoResult::Ok { count } -> check_own(plan, count, buf[0], foreign),
        |fs|::IoResult::Error { kind } -> fail(plan)
    }
    machine check_own(plan: @mutable BuildPlan, count: u64, byte: u8, foreign: |fs|::IoResult) {
        transition count == 1u64 && byte == 83u8 {
            true -> check_foreign(plan, foreign),
            false -> fail(plan)
        }
    }
    machine check_foreign(plan: @mutable BuildPlan, foreign: |fs|::IoResult) {
        transition foreign {
            |fs|::IoResult::Error { kind } -> check_foreign_kind(plan, kind),
            |fs|::IoResult::Ok { count } -> fail(plan)
        }
    }
    machine check_foreign_kind(plan: @mutable BuildPlan, kind: |fs|::ErrorKind) {
        transition kind {
            |fs|::ErrorKind::NotFound -> ok(plan),
            _ -> fail(plan)
        }
    }
    machine ok(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "sibling" };
    }
    machine fail(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::InterpretedBuild { entry: "sibling-check-failed.omg" };
    }
}"#,
    )
    .unwrap();
    fs::write(
        sibling.join("main.omg"),
        "public machine ok() -> u32 { 2u32 }",
    )
    .unwrap();

    fs::write(
        application_directory.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
use {omega}/build/filesystem.omg as fs;
machine register_firmware<'storage>(plan: @mutable BuildPlan<'storage>) -> DependencyRegistration {
    mutable tree: |fs|::MemoryFilesystem = |fs|::create_memory(plan);
    _ = |fs|::write_memory(@mutable tree, "expected.sha256", "OK-1");
    let view: ChildFilesystem<'storage> = |fs|::into_read_only_view(plan, tree);
    let firmware: DependencyDescription<'storage> = |dependency|::from_source(
        Source::Path { location: "../firmware" }
    );
    let configured: DependencyDescription<'storage> = |dependency|::with_filesystem(firmware, view);
    Build::dependency(plan, configured)
}
machine build(plan: @mutable BuildPlan) {
    _ = register_firmware(plan);
    _ = Build::dependency(plan, Source::Path { location: "../sibling" });
    plan.product = BuildProduct::Package { name: "app" };
}"#,
    )
    .unwrap();
    fs::write(
        application_directory.join("main.omg"),
        "public machine ok() -> u32 { 0u32 }",
    )
    .unwrap();

    let (command_succeeded, report) = run_check(&application_directory, &[]);
    assert!(command_succeeded, "{report}");
}

/// A parent can borrow a memory filesystem held through its Build return, while
/// a helper lending a local backing or a parent mutating borrowed backing while
/// the child's loan is live is rejected by the checker.
#[test]
fn borrowed_view_survives_only_when_backing_and_access_remain_valid() {
    let sandbox = TemporaryDirectory::create("delegated-fs-borrow", false).unwrap();
    let root = sandbox.path();
    let child = root.join("child");
    fs::create_dir_all(&child).unwrap();
    fs::write(
        child.join("build.omg"),
        r#"use {omega}/build/filesystem.omg as fs;
machine build(plan: @mutable BuildPlan) blocks? {
    mutable buf: [u8; 1] = [0u8];
    let loaded: |fs|::IoResult = blocks? |fs|::read_all("token.txt", @mutable buf[..], 1u64);
    transition loaded {
        |fs|::IoResult::Ok { count } -> check(plan, count, buf[0]),
        |fs|::IoResult::Error { kind } -> fail(plan)
    }
    machine check(plan: @mutable BuildPlan, count: u64, byte: u8) {
        transition count == 1u64 && byte == 66u8 {
            true -> ok(plan),
            false -> fail(plan)
        }
    }
    machine ok(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "child" };
    }
    machine fail(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::InterpretedBuild { entry: "child-borrow-failed.omg" };
    }
}"#,
    )
    .unwrap();
    fs::write(
        child.join("main.omg"),
        "public machine ok() -> u32 { 1u32 }",
    )
    .unwrap();

    // Positive twin: a parent creates `tree` in `build`, borrows it for a child
    // via `Build::dependency_borrowed`, joins the child with `Build::finish_borrowed`,
    // and only then releases the borrow.
    let valid_borrow = root.join("valid_borrow");
    fs::create_dir_all(&valid_borrow).unwrap();
    fs::write(
        valid_borrow.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
use {omega}/build/filesystem.omg as fs;
machine build(plan: @mutable BuildPlan) suspends? {
    mutable tree: |fs|::MemoryFilesystem = |fs|::create_memory(plan);
    _ = |fs|::write_memory(@mutable tree, "token.txt", "B");
    let view: ChildFilesystem = |fs|::borrow_read_only_view(@tree);
    let dep: DependencyDescription = |dependency|::with_filesystem(
        |dependency|::from_source(Source::Path { location: "../child" }),
        view
    );
    let reg: BorrowedRegistration = Build::dependency_borrowed(plan, dep);
    suspends? Build::finish_borrowed(plan, reg);
    plan.product = BuildProduct::Package { name: "valid_borrow" };
}"#,
    )
    .unwrap();
    fs::write(
        valid_borrow.join("main.omg"),
        "public machine ok() -> u32 { 0u32 }",
    )
    .unwrap();
    let (command_succeeded, report) = run_check(&valid_borrow, &[]);
    assert!(
        command_succeeded,
        "valid parent borrow held through child completion must succeed: {report}"
    );

    // Negative twin 1: a helper creates a local MemoryFilesystem and tries to lend it.
    let bad_helper = root.join("bad_helper");
    fs::create_dir_all(&bad_helper).unwrap();
    fs::write(
        bad_helper.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
use {omega}/build/filesystem.omg as fs;
machine lend_local<'storage>(plan: @mutable BuildPlan<'storage>) -> DependencyRegistration {
    mutable tree: |fs|::MemoryFilesystem = |fs|::create_memory(plan);
    _ = |fs|::write_memory(@mutable tree, "token.txt", "B");
    let view: ChildFilesystem = |fs|::borrow_read_only_view(@tree);
    let dep: DependencyDescription = |dependency|::with_filesystem(
        |dependency|::from_source(Source::Path { location: "../child" }),
        view
    );
    Build::dependency(plan, dep)
}
machine build(plan: @mutable BuildPlan) {
    _ = lend_local(plan);
    plan.product = BuildProduct::Package { name: "bad_helper" };
}"#,
    )
    .unwrap();
    let (command_succeeded, report) = run_check(&bad_helper, &[]);
    assert!(
        !command_succeeded,
        "lending a helper local to a child must be rejected: {report}"
    );

    // Negative twin 2: mutating a parent-owned MemoryFilesystem while a child's
    // borrowed view is still live must be rejected.
    let bad_mutation = root.join("bad_mutation");
    fs::create_dir_all(&bad_mutation).unwrap();
    fs::write(
        bad_mutation.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
use {omega}/build/filesystem.omg as fs;
machine build(plan: @mutable BuildPlan) suspends? {
    mutable tree: |fs|::MemoryFilesystem = |fs|::create_memory(plan);
    _ = |fs|::write_memory(@mutable tree, "token.txt", "B");
    let view: ChildFilesystem = |fs|::borrow_read_only_view(@tree);
    let dep: DependencyDescription = |dependency|::with_filesystem(
        |dependency|::from_source(Source::Path { location: "../child" }),
        view
    );
    let reg: BorrowedRegistration = Build::dependency_borrowed(plan, dep);
    _ = |fs|::write_memory(@mutable tree, "token.txt", "X");
    suspends? Build::finish_borrowed(plan, reg);
    plan.product = BuildProduct::Package { name: "bad_mutation" };
}"#,
    )
    .unwrap();
    let (command_succeeded, report) = run_check(&bad_mutation, &[]);
    assert!(
        !command_succeeded,
        "mutating backing while a child borrow is live must be rejected: {report}"
    );
}

/// Two concurrent children reading the same path (`config.txt`) from different
/// delegated views each observe their own bytes without interference.
#[test]
fn two_concurrent_children_read_same_path_from_different_views() {
    let sandbox = TemporaryDirectory::create("delegated-fs-concurrent", false).unwrap();
    let root = sandbox.path();
    for (name, expected_byte) in [("child_a", 65u8), ("child_b", 66u8)] {
        let directory = root.join(name);
        fs::create_dir_all(&directory).unwrap();
        fs::write(
            directory.join("build.omg"),
            format!(
                r#"use {{omega}}/build/filesystem.omg as fs;
machine build(plan: @mutable BuildPlan) blocks? {{
    mutable buf: [u8; 1] = [0u8];
    let loaded: |fs|::IoResult = blocks? |fs|::read_all("config.txt", @mutable buf[..], 1u64);
    transition loaded {{
        |fs|::IoResult::Ok {{ count }} -> check(plan, count, buf[0]),
        |fs|::IoResult::Error {{ kind }} -> fail(plan)
    }}
    machine check(plan: @mutable BuildPlan, count: u64, byte: u8) {{
        transition count == 1u64 && byte == {expected_byte}u8 {{
            true -> ok(plan),
            false -> fail(plan)
        }}
    }}
    machine ok(plan: @mutable BuildPlan) {{
        plan.product = BuildProduct::Package {{ name: "{name}" }};
    }}
    machine fail(plan: @mutable BuildPlan) {{
        plan.product = BuildProduct::InterpretedBuild {{ entry: "{name}-wrong-byte.omg" }};
    }}
}}"#
            ),
        )
        .unwrap();
        fs::write(
            directory.join("main.omg"),
            "public machine ok() -> u32 { 1u32 }",
        )
        .unwrap();
    }

    for (application_name, child_name, content) in
        [("app_a", "child_a", "A"), ("app_b", "child_b", "B")]
    {
        let application_directory = root.join(application_name);
        fs::create_dir_all(&application_directory).unwrap();
        fs::write(
            application_directory.join("build.omg"),
            format!(
                r#"use {{omega}}/build/dependency.omg;
use {{omega}}/build/filesystem.omg as fs;
machine register<'storage>(plan: @mutable BuildPlan<'storage>) -> DependencyRegistration {{
    mutable tree: |fs|::MemoryFilesystem = |fs|::create_memory(plan);
    _ = |fs|::write_memory(@mutable tree, "config.txt", "{content}");
    let view: ChildFilesystem<'storage> = |fs|::into_read_only_view(plan, tree);
    let dep: DependencyDescription<'storage> = |dependency|::with_filesystem(
        |dependency|::from_source(Source::Path {{ location: "../{child_name}" }}),
        view
    );
    Build::dependency(plan, dep)
}}
machine build(plan: @mutable BuildPlan) {{
    _ = register(plan);
    plan.product = BuildProduct::Package {{ name: "{application_name}" }};
}}"#
            ),
        )
        .unwrap();
        fs::write(
            application_directory.join("main.omg"),
            "public machine ok() -> u32 { 0u32 }",
        )
        .unwrap();
    }

    let application_a = root.join("app_a");
    let application_b = root.join("app_b");
    let handle_a = std::thread::spawn(move || run_check(&application_a, &[]));
    let handle_b = std::thread::spawn(move || run_check(&application_b, &[]));
    let (ok_a, report_a) = handle_a.join().unwrap();
    let (ok_b, report_b) = handle_b.join().unwrap();
    assert!(ok_a, "child A failed: {report_a}");
    assert!(ok_b, "child B failed: {report_b}");
}

/// A Build that requires an unbound host service is rejected before entry, so
/// an observable write before the unbound call never executes.
#[test]
fn missing_binding_is_rejected_before_first_observable_write() {
    let sandbox = TemporaryDirectory::create("missing-binding-before-write", false).unwrap();
    let root = sandbox.path();
    let application_directory = root.join("app");
    let service_directory = root.join("svc");
    let output_directory = root.join("out");
    fs::create_dir_all(&application_directory).unwrap();
    fs::create_dir_all(&service_directory).unwrap();
    fs::create_dir_all(&output_directory).unwrap();
    fs::write(
        service_directory.join("build.omg"),
        r#"machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "svc" };
}"#,
    )
    .unwrap();
    fs::write(
        service_directory.join("main.omg"),
        r#"public boundary trait UnboundService {
    machine ping() -> u32 reaches none;
}"#,
    )
    .unwrap();
    fs::write(
        application_directory.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    let svc: DependencyDescription = |dependency|::from_source(Source::Path { location: "../svc" });
    _ = Build::dependency(plan, svc);
    plan.directories = Build::forward_readwrite(plan.directories, "/out", "/out");
    plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}"#,
    )
    .unwrap();
    fs::write(
        application_directory.join("configure.omg"),
        r#"use {omega}/build/filesystem.omg as fs;
use {svc}/main.omg as svc;
machine build(plan: @mutable BuildPlan) blocks? {
    _ = blocks? |fs|::write_all("/out/leaked.txt", "should-not-exist");
    _ = |svc|::UnboundService::ping();
    plan.product = BuildProduct::Package { name: "app" };
}"#,
    )
    .unwrap();
    let library = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| support::repository_root().join("source/library"));
    let mount = format!("{}::/out", output_directory.display());
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .env("OMEGA_LIBRARY_ROOT", &library)
        .args([
            "build",
            "--build-directories-readwrite",
            &mount,
            "build.omg",
        ])
        .current_dir(&application_directory)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        !output.status.success(),
        "missing binding must be rejected: {report}"
    );
    assert!(
        report.contains("before entry; no interpreter provider or host binding was supplied"),
        "{report}"
    );
    assert!(
        !output_directory.join("leaked.txt").exists(),
        "observable write must not happen when a binding is missing"
    );
}
