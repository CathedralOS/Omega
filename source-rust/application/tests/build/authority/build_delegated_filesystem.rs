// Integration tests for delegated child filesystem views (`|dependency|::with_filesystem`),
// borrowed memory-filesystem lifetimes, concurrent view isolation, and pre-entry missing-binding
// rejection (`wiki/spec/build/scoped_execution.md`).

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;

use std::path::Path;

fn run_check(directory: &Path, extra_arguments: &[&str]) -> (bool, String) {
    let library_root = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(project::library_root_directory);
    let arguments = [&["--check"][..], extra_arguments, &["build.omg"]].concat();
    let output = project::omega_with_env(
        directory,
        &arguments,
        &[("OMEGA_LIBRARY_ROOT", library_root.to_str().unwrap())],
    );
    (output.status.success(), project::combined_output(&output))
}

fn single_byte_reader_build(
    package_name: &str,
    file_name: &str,
    expected_byte: u8,
    failure_entry: &str,
) -> String {
    format!(
        "use {{omega}}/build/filesystem.omg as fs;\n\
machine build(plan: @mutable BuildPlan) blocks? {{\n\
    mutable buf: [u8; 1] = [0u8];\n\
    let loaded: |fs|::IoResult = blocks? |fs|::read_all(\"{file_name}\", @mutable buf[..], 1u64);\n\
    transition loaded {{ |fs|::IoResult::Ok {{ count }} -> check(plan, count, buf[0]), |fs|::IoResult::Error {{ kind }} -> fail(plan) }}\n\
    machine check(plan: @mutable BuildPlan, count: u64, byte: u8) {{\n\
        transition count == 1u64 && byte == {expected_byte}u8 {{ true -> ok(plan), false -> fail(plan) }}\n\
    }}\n\
    machine ok(plan: @mutable BuildPlan) {{ plan.product = BuildProduct::Package {{ name: \"{package_name}\" }}; }}\n\
    machine fail(plan: @mutable BuildPlan) {{ plan.product = BuildProduct::InterpretedBuild {{ entry: \"{failure_entry}\" }}; }}\n\
}}"
    )
}

fn memory_view_parent_build(
    app_name: &str,
    child_location: &str,
    file_name: &str,
    file_content: &str,
    extra_build_statements: &str,
) -> String {
    format!(
        "use {{omega}}/build/dependency.omg;\n\
use {{omega}}/build/filesystem.omg as fs;\n\
machine register_child<'storage>(plan: @mutable BuildPlan<'storage>) -> DependencyRegistration {{\n\
    mutable tree: |fs|::MemoryFilesystem = |fs|::create_memory(plan);\n\
    _ = |fs|::write_memory(@mutable tree, \"{file_name}\", \"{file_content}\");\n\
    let view: ChildFilesystem<'storage> = |fs|::into_read_only_view(plan, tree);\n\
    let dependency: DependencyDescription<'storage> = |dependency|::with_filesystem(\n\
        |dependency|::from_source(Source::Path {{ location: \"{child_location}\" }}),\n\
        view\n\
    );\n\
    Build::dependency(plan, dependency)\n\
}}\n\
machine build(plan: @mutable BuildPlan) {{\n\
    _ = register_child(plan);\n\
{extra_build_statements}    plan.product = BuildProduct::Package {{ name: \"{app_name}\" }};\n\
}}"
    )
}

/// A helper can create a local memory filesystem, populate it, move an owned read-only view into
/// `|dependency|::with_filesystem`, and return. The child sees only the supplied view (its own
/// package files are absent and writes are denied), while a sibling registered with defaults keeps
/// its own package view.
#[test]
fn helper_transfers_owned_view_and_override_reaches_only_intended_child() {
    let firmware_build = "use {omega}/build/filesystem.omg as fs;\n\
machine build(plan: @mutable BuildPlan) blocks? {\n\
    mutable buf: [u8; 4] = [0u8, 0u8, 0u8, 0u8];\n\
    let loaded: |fs|::IoResult = blocks? |fs|::read_all(\"expected.sha256\", @mutable buf[..], 4u64);\n\
    let hidden: |fs|::IoResult = blocks? |fs|::read_all(\"build.omg\", @mutable buf[..], 1u64);\n\
    let denied: |fs|::UnitResult = blocks? |fs|::write_all(\"escape.txt\", \"no\");\n\
    transition loaded { |fs|::IoResult::Ok { count } -> check_bytes(plan, count, buf[0], hidden, denied), |fs|::IoResult::Error { kind } -> fail(plan) }\n\
    machine check_bytes(plan: @mutable BuildPlan, count: u64, first: u8, hidden: |fs|::IoResult, denied: |fs|::UnitResult) {\n\
        transition count == 4u64 && first == 79u8 { true -> check_hidden(plan, hidden, denied), false -> fail(plan) }\n\
    }\n\
    machine check_hidden(plan: @mutable BuildPlan, hidden: |fs|::IoResult, denied: |fs|::UnitResult) {\n\
        transition hidden { |fs|::IoResult::Error { kind } -> check_hidden_kind(plan, kind, denied), |fs|::IoResult::Ok { count } -> fail(plan) }\n\
    }\n\
    machine check_hidden_kind(plan: @mutable BuildPlan, kind: |fs|::ErrorKind, denied: |fs|::UnitResult) {\n\
        transition kind { |fs|::ErrorKind::NotFound -> check_denied(plan, denied), _ -> fail(plan) }\n\
    }\n\
    machine check_denied(plan: @mutable BuildPlan, denied: |fs|::UnitResult) {\n\
        transition denied { |fs|::UnitResult::Error { kind } -> check_denied_kind(plan, kind), |fs|::UnitResult::Ok -> fail(plan) }\n\
    }\n\
    machine check_denied_kind(plan: @mutable BuildPlan, kind: |fs|::ErrorKind) {\n\
        transition kind { |fs|::ErrorKind::PermissionDenied -> ok(plan), _ -> fail(plan) }\n\
    }\n\
    machine ok(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: \"firmware\" }; }\n\
    machine fail(plan: @mutable BuildPlan) { plan.product = BuildProduct::InterpretedBuild { entry: \"firmware-check-failed.omg\" }; }\n\
}";
    let sibling_build = "use {omega}/build/filesystem.omg as fs;\n\
machine build(plan: @mutable BuildPlan) blocks? {\n\
    mutable buf: [u8; 1] = [0u8];\n\
    let own: |fs|::IoResult = blocks? |fs|::read_all(\"sibling.cfg\", @mutable buf[..], 1u64);\n\
    let foreign: |fs|::IoResult = blocks? |fs|::read_all(\"expected.sha256\", @mutable buf[..], 1u64);\n\
    transition own { |fs|::IoResult::Ok { count } -> check_own(plan, count, buf[0], foreign), |fs|::IoResult::Error { kind } -> fail(plan) }\n\
    machine check_own(plan: @mutable BuildPlan, count: u64, byte: u8, foreign: |fs|::IoResult) {\n\
        transition count == 1u64 && byte == 83u8 { true -> check_foreign(plan, foreign), false -> fail(plan) }\n\
    }\n\
    machine check_foreign(plan: @mutable BuildPlan, foreign: |fs|::IoResult) {\n\
        transition foreign { |fs|::IoResult::Error { kind } -> check_foreign_kind(plan, kind), |fs|::IoResult::Ok { count } -> fail(plan) }\n\
    }\n\
    machine check_foreign_kind(plan: @mutable BuildPlan, kind: |fs|::ErrorKind) {\n\
        transition kind { |fs|::ErrorKind::NotFound -> ok(plan), _ -> fail(plan) }\n\
    }\n\
    machine ok(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: \"sibling\" }; }\n\
    machine fail(plan: @mutable BuildPlan) { plan.product = BuildProduct::InterpretedBuild { entry: \"sibling-check-failed.omg\" }; }\n\
}";
    let app_build = memory_view_parent_build(
        "app",
        "../firmware",
        "expected.sha256",
        "OK-1",
        "    _ = Build::dependency(plan, Source::Path { location: \"../sibling\" });\n",
    );
    let scratch_directory = project::stage(
        "delegated-fs-owned-override",
        &[
            ("firmware/build.omg", firmware_build),
            ("firmware/main.omg", "public machine ok() -> u32 { 1u32 }"),
            ("sibling/sibling.cfg", "S"),
            ("sibling/build.omg", sibling_build),
            ("sibling/main.omg", "public machine ok() -> u32 { 2u32 }"),
            ("app/build.omg", &app_build),
            ("app/main.omg", "public machine ok() -> u32 { 0u32 }"),
        ],
    );
    let (succeeded, report) = run_check(&scratch_directory.path().join("app"), &[]);
    assert!(succeeded, "{report}");
}

/// A parent can borrow a memory filesystem held through its Build return, while a helper lending
/// a local backing or a parent mutating borrowed backing while the child's loan is live is rejected.
#[test]
fn borrowed_view_survives_only_when_backing_and_access_remain_valid() {
    let child_build = single_byte_reader_build("child", "token.txt", 66, "child-borrow-failed.omg");
    let valid_borrow_build = r#"use {omega}/build/dependency.omg;
use {omega}/build/filesystem.omg as fs;
machine build(plan: @mutable BuildPlan) suspends? {
    mutable tree: |fs|::MemoryFilesystem = |fs|::create_memory(plan);
    _ = |fs|::write_memory(@mutable tree, "token.txt", "B");
    let view: ChildFilesystem = |fs|::borrow_read_only_view(@tree);
    let dep: DependencyDescription = |dependency|::with_filesystem(|dependency|::from_source(Source::Path { location: "../child" }), view);
    let reg: BorrowedRegistration = Build::dependency_borrowed(plan, dep);
    suspends? Build::finish_borrowed(plan, reg);
    plan.product = BuildProduct::Package { name: "valid_borrow" };
}"#;
    let bad_helper_build = r#"use {omega}/build/dependency.omg;
use {omega}/build/filesystem.omg as fs;
machine lend_local<'storage>(plan: @mutable BuildPlan<'storage>) -> DependencyRegistration {
    mutable tree: |fs|::MemoryFilesystem = |fs|::create_memory(plan);
    _ = |fs|::write_memory(@mutable tree, "token.txt", "B");
    let view: ChildFilesystem = |fs|::borrow_read_only_view(@tree);
    let dep: DependencyDescription = |dependency|::with_filesystem(|dependency|::from_source(Source::Path { location: "../child" }), view);
    Build::dependency(plan, dep)
}
machine build(plan: @mutable BuildPlan) { _ = lend_local(plan); plan.product = BuildProduct::Package { name: "bad_helper" }; }"#;
    let bad_mutation_build = valid_borrow_build
        .replace(
            "    suspends? Build::finish_borrowed(plan, reg);",
            "    _ = |fs|::write_memory(@mutable tree, \"token.txt\", \"X\");\n    suspends? Build::finish_borrowed(plan, reg);",
        )
        .replace("\"valid_borrow\"", "\"bad_mutation\"");
    assert!(bad_mutation_build.contains("\"X\""));

    let scratch_directory = project::stage(
        "delegated-fs-borrow",
        &[
            ("child/build.omg", &child_build),
            ("child/main.omg", "public machine ok() -> u32 { 1u32 }"),
            ("valid_borrow/build.omg", valid_borrow_build),
            (
                "valid_borrow/main.omg",
                "public machine ok() -> u32 { 0u32 }",
            ),
            ("bad_helper/build.omg", bad_helper_build),
            ("bad_mutation/build.omg", &bad_mutation_build),
        ],
    );
    let root = scratch_directory.path();

    let (succeeded, report) = run_check(&root.join("valid_borrow"), &[]);
    assert!(
        succeeded,
        "valid parent borrow held through child completion must succeed: {report}"
    );

    for (subdirectory, message) in [
        (
            "bad_helper",
            "lending a helper local to a child must be rejected",
        ),
        (
            "bad_mutation",
            "mutating backing while a child borrow is live must be rejected",
        ),
    ] {
        let (succeeded, report) = run_check(&root.join(subdirectory), &[]);
        assert!(!succeeded, "{message}: {report}");
    }
}

/// Two concurrent children reading the same path (`config.txt`) from different delegated views
/// each observe their own bytes without interference.
#[test]
fn two_concurrent_children_read_same_path_from_different_views() {
    let child_a_build =
        single_byte_reader_build("child_a", "config.txt", 65, "child_a-wrong-byte.omg");
    let child_b_build =
        single_byte_reader_build("child_b", "config.txt", 66, "child_b-wrong-byte.omg");
    let app_a_build = memory_view_parent_build("app_a", "../child_a", "config.txt", "A", "");
    let app_b_build = memory_view_parent_build("app_b", "../child_b", "config.txt", "B", "");
    let scratch_directory = project::stage(
        "delegated-fs-concurrent",
        &[
            ("child_a/build.omg", &child_a_build),
            ("child_a/main.omg", "public machine ok() -> u32 { 1u32 }"),
            ("child_b/build.omg", &child_b_build),
            ("child_b/main.omg", "public machine ok() -> u32 { 1u32 }"),
            ("app_a/build.omg", &app_a_build),
            ("app_a/main.omg", "public machine ok() -> u32 { 0u32 }"),
            ("app_b/build.omg", &app_b_build),
            ("app_b/main.omg", "public machine ok() -> u32 { 0u32 }"),
        ],
    );
    let app_a = scratch_directory.path().join("app_a");
    let app_b = scratch_directory.path().join("app_b");
    let handle_a = std::thread::spawn(move || run_check(&app_a, &[]));
    let handle_b = std::thread::spawn(move || run_check(&app_b, &[]));
    let (ok_a, report_a) = handle_a.join().unwrap();
    let (ok_b, report_b) = handle_b.join().unwrap();
    assert!(ok_a, "child A failed: {report_a}");
    assert!(ok_b, "child B failed: {report_b}");
}

/// A Build that requires an unbound host service is rejected before entry, so an observable write
/// before the unbound call never executes.
#[test]
fn missing_binding_is_rejected_before_first_observable_write() {
    let scratch_directory = project::stage(
        "missing-binding-before-write",
        &[
            (
                "svc/build.omg",
                &build_manifest::package_manifest("svc", "", ""),
            ),
            (
                "svc/main.omg",
                "public boundary trait UnboundService { machine ping() -> u32 reaches none; }",
            ),
            (
                "app/build.omg",
                "use {omega}/build/dependency.omg;\n\
machine build(plan: @mutable BuildPlan) {\n\
    let svc: DependencyDescription = |dependency|::from_source(Source::Path { location: \"../svc\" });\n\
    _ = Build::dependency(plan, svc);\n\
    plan.directories = Build::forward_readwrite(plan.directories, \"/out\", \"/out\");\n\
    plan.product = BuildProduct::InterpretedBuild { entry: \"configure.omg\" };\n\
}",
            ),
            (
                "app/configure.omg",
                "use {omega}/build/filesystem.omg as fs;\n\
use {svc}/main.omg as svc;\n\
machine build(plan: @mutable BuildPlan) blocks? {\n\
    _ = blocks? |fs|::write_all(\"/out/leaked.txt\", \"should-not-exist\");\n\
    _ = |svc|::UnboundService::ping();\n\
    plan.product = BuildProduct::Package { name: \"app\" };\n\
}",
            ),
        ],
    );
    let out_directory = scratch_directory.path().join("out");
    std::fs::create_dir_all(&out_directory).unwrap();
    let library_root = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(project::library_root_directory);
    let mount_argument = format!("{}::/out", out_directory.display());
    let output = project::omega_with_env(
        &scratch_directory.path().join("app"),
        &[
            "build",
            "--build-directories-readwrite",
            &mount_argument,
            "build.omg",
        ],
        &[("OMEGA_LIBRARY_ROOT", library_root.to_str().unwrap())],
    );
    project::assert_output_refused(
        &output,
        &["before entry; no interpreter provider or host binding was supplied"],
        "missing host binding",
    );
    assert!(
        !out_directory.join("leaked.txt").exists(),
        "observable write must not happen when a binding is missing"
    );
}
