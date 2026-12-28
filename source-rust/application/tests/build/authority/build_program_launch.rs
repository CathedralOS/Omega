// Integration tests for path-based Build program launch pinning, subset delegation, directory remapping, and version-4 review enforcement (`wiki/spec/build/program_launch.md`, `wiki/spec/packages/acceptance.md#restricted-build-acceptance`).
#![cfg(all(
    any(target_os = "linux", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

#[path = "../../support/project.rs"]
mod project;

use package_compilation::BuildSnapshotRequest;
use package_compilation::build_declarations::BuildDeclaration;
use package_compilation::build_execution::{
    BuildProgramInvocation, ProgramLaunchTable, RestrictedBuildGrants, RestrictedBuildOperation,
    RestrictedBuildRequest,
};
use package_manager::project::{ProjectInput, RootBuildInputs, open_products};
use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMappings};
use platform_custody::temporary_directory::TemporaryDirectory;
use project_build::{PlanningRequest, PlanningSources, interpret, prepare};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

struct Accepted(RestrictedBuildRequest);

impl RestrictedBuildGrants for Accepted {
    fn admits(
        &mut self,
        _: &package_compilation::build_execution::RestrictedBuildSite,
        requested: &RestrictedBuildRequest,
    ) -> Result<bool, Vec<diagnostics::Diagnostic>> {
        Ok(requested == &self.0)
    }
}

fn omega_executable_path() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_omega"))
}

fn format_output(output: &Output) -> String {
    format!(
        "status={:?}\n{}",
        output.status.code(),
        project::combined_output(output)
    )
}

fn run_omega(working_directory: &Path, arguments: &[&str]) -> Output {
    let library_root = project::library_root_directory();
    project::omega_with_env(
        working_directory,
        arguments,
        &[("OMEGA_LIBRARY_ROOT", library_root.to_str().unwrap())],
    )
}

fn configure_library() {
    package_compilation::toolchain_library::configure(&project::library_root_directory()).unwrap();
}

fn launch_and_check_exit_build(
    guest_path: &str,
    argument_literals: &str,
    expected_status: u32,
    ok_package_name: &str,
    fail_package_name: &str,
) -> String {
    format!(
        r#"use {{omega}}/build/program.omg;
machine build(builder: @mutable BuildPlan) blocks? {{
    let args: {argument_literals};
    let outcome: |program|::RunResult = blocks? |program|::launch_program("{guest_path}", @args[..]);
    transition outcome {{
        |program|::RunResult::Exited {{ status }} -> check(builder, status),
        _ -> failed(builder)
    }}
    machine check(builder: @mutable BuildPlan, status: u32) {{
        transition status {{ {expected_status}u32 -> ok(builder), _ -> failed(builder) }}
    }}
    machine ok(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Package {{ name: "{ok_package_name}" }}; }}
    machine failed(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Package {{ name: "{fail_package_name}" }}; }}
}}"#
    )
}

fn extract_package_name(declaration: Option<&BuildDeclaration>) -> &str {
    let Some(BuildDeclaration::Package(package)) = declaration else {
        panic!("expected package declaration, got {declaration:?}");
    };
    package.name.as_str()
}

/// Build a native guest executable supporting modes:
/// - `args`: verifies `argv[2]==""`, `argv[3]=="two words"`, `argv[4]=="last"`, clean env; exits 47
/// - `copy-file`: reads `input.txt` (`"hello"`), verifies read-only, writes `receipt.txt` (`"packed"`), exits 47
/// - `tag-exit <N>`: exits with code N
/// - `abort`: terminates abnormally
/// - `never`: loops forever (for timeout)
/// - `descendant <marker>`: spawns detached sleeping child that would write `<marker>` after 300ms, exits 19
#[cfg(windows)]
fn build_tool(root_directory: &Path, tool_name: &str) -> PathBuf {
    let source_path = root_directory.join(format!("{tool_name}.rs"));
    let executable_path = root_directory.join(format!("{tool_name}.exe"));
    fs::write(
        &source_path,
        r#"use std::{env, fs, process, thread, time::Duration};
fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 { process::exit(1); }
    match args[1].as_str() {
        "args" => {
            if env::vars_os().next().is_some() { process::exit(3); }
            if args.len() == 5 && args[2] == "" && args[3] == "two words" && args[4] == "last" {
                process::exit(47);
            }
            process::exit(9);
        }
        "copy-file" => {
            if fs::read("input.txt").ok().as_deref() != Some(b"hello") { process::exit(5); }
            if fs::write("input.txt", b"mutated").is_ok() { process::exit(6); }
            if fs::write("receipt.txt", b"packed").is_err() { process::exit(7); }
            process::exit(47);
        }
        "tag-exit" => {
            let code = args.get(2).and_then(|s| s.parse::<i32>().ok()).unwrap_or(2);
            process::exit(code);
        }
        "abort" => {
            #[link(name = "kernel32")]
            extern "system" {
                fn RaiseException(code: u32, flags: u32, count: u32, args: *const usize);
            }
            unsafe { RaiseException(0xC000_0005, 1, 0, std::ptr::null()) };
        }
        "never" => loop { thread::sleep(Duration::from_secs(1)); },
        "sleep-child" => {
            thread::sleep(Duration::from_millis(300));
            if let Some(path) = args.get(2) { let _ = fs::write(path, "survived"); }
            process::exit(0);
        }
        "descendant" => {
            let exe = env::current_exe().unwrap();
            let marker = args.get(2).cloned().unwrap_or_default();
            let _ = process::Command::new(exe).args(["sleep-child", &marker]).spawn().unwrap();
            process::exit(19);
        }
        _ => process::exit(11),
    }
}
"#,
    )
    .unwrap();
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let status = Command::new(rustc)
        .args(["-O", "-o"])
        .arg(&executable_path)
        .arg(&source_path)
        .status()
        .unwrap();
    assert!(status.success(), "failed to compile Windows tool fixture");
    executable_path
}

#[cfg(target_os = "linux")]
fn build_tool(root_directory: &Path, tool_name: &str) -> PathBuf {
    let source_path = root_directory.join(format!("{tool_name}.c"));
    let executable_path = root_directory.join(tool_name);
    fs::write(
        &source_path,
        r#"#define _GNU_SOURCE
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
extern char **environ;
int main(int argc, char **argv) {
    if (argc < 2) return 1;
    if (!strcmp(argv[1], "args")) {
        if (environ[0]) return 3;
        return argc == 5 && !strcmp(argv[2], "") && !strcmp(argv[3], "two words") && !strcmp(argv[4], "last") ? 47 : 9;
    }
    if (!strcmp(argv[1], "copy-file")) {
        char buf[16] = {0};
        FILE *f = fopen("input.txt", "rb");
        if (!f || fread(buf, 1, 5, f) != 5 || fclose(f) != 0 || strcmp(buf, "hello")) return 5;
        if (fopen("input.txt", "wb")) return 6;
        FILE *o = fopen("receipt.txt", "wb");
        if (!o || fputs("packed", o) < 0 || fclose(o) != 0) return 7;
        return 47;
    }
    if (!strcmp(argv[1], "tag-exit")) {
        return argc >= 3 ? atoi(argv[2]) : 2;
    }
    if (!strcmp(argv[1], "abort")) return raise(SIGTERM);
    if (!strcmp(argv[1], "never")) for (;;) sleep(1);
    if (!strcmp(argv[1], "descendant")) {
        int ready[2];
        if (pipe(ready)) return 7;
        pid_t c = fork();
        if (c < 0) return 8;
        if (c == 0) {
            close(ready[0]);
            if (setsid() < 0 || write(ready[1], "R", 1) != 1) return 9;
            for (;;) sleep(1);
        }
        char b;
        close(ready[1]);
        return read(ready[0], &b, 1) == 1 && b == 'R' ? 19 : 10;
    }
    return 11;
}
"#,
    )
    .unwrap();
    let status = Command::new("cc")
        .args(["-static", "-O2"])
        .arg(&source_path)
        .arg("-o")
        .arg(&executable_path)
        .status()
        .unwrap();
    assert!(
        status.success(),
        "failed to compile static Linux tool fixture"
    );
    executable_path
}

#[test]
fn path_based_launch_pins_image_checks_ceiling_and_handles_all_completion_outcomes() {
    configure_library();
    let scratch_directory = project::stage(
        "path-launch-core",
        &[
            ("app/input.txt", "hello"),
            (
                "app/build.omg",
                r#"use {omega}/build/program.omg;

machine unused_helper() -> |program|::RunResult blocks? {
    let args: [@[u8]; 1] = ["never"];
    blocks? |program|::launch_program("/tools/unused", @args[..])
}

machine build(builder: @mutable BuildPlan) blocks? {
    let a1: [@[u8]; 4] = ["args", "", "two words", "last"];
    let r1: |program|::RunResult = blocks? |program|::launch_program("/tools/packer", @a1[..]);
    let a2: [@[u8]; 1] = ["copy-file"];
    let r2: |program|::RunResult = blocks? |program|::launch_program("/tools/packer", @a2[..]);
    let bad_arg: [u8; 3] = [97u8, 0u8, 98u8];
    let a3: [@[u8]; 1] = [@bad_arg[..]];
    let r3: |program|::RunResult = blocks? |program|::launch_program("/tools/packer", @a3[..]);
    let a4: [@[u8]; 1] = ["abort"];
    let r4: |program|::RunResult = blocks? |program|::launch_program("/tools/packer", @a4[..]);
    let a5: [@[u8]; 1] = ["never"];
    let r5: |program|::RunResult = blocks? |program|::launch_program("/tools/short", @a5[..]);
    let a6: [@[u8]; 2] = ["tag-exit", "7"];
    let r6: |program|::RunResult = blocks? |program|::launch_program("/tools/packer", @a6[..]);

    match is_exit(r1, 47u32)
        && is_exit(r2, 47u32)
        && is_start_failed(r3)
        && is_abnormal(r4)
        && is_timed_out(r5)
        && is_exit(r6, 7u32)
    {
        true -> seal(builder),
        false -> failed(builder)
    };

    machine is_exit(r: |program|::RunResult, expected: u32) -> bool8 {
        let outcome: bool8 = match r {
            |program|::RunResult::Exited { status } -> { status == expected },
            _ -> false
        };
        outcome
    }
    machine is_start_failed(r: |program|::RunResult) -> bool8 {
        transition r { |program|::RunResult::StartFailed -> true, _ -> false }
    }
    machine is_abnormal(r: |program|::RunResult) -> bool8 {
        transition r { |program|::RunResult::AbnormalExit -> true, _ -> false }
    }
    machine is_timed_out(r: |program|::RunResult) -> bool8 {
        transition r { |program|::RunResult::TimedOut -> true, _ -> false }
    }
    machine seal(builder: @mutable BuildPlan) {
        let needed: RequiredOutput = Build::require_artifact(builder, "receipt.txt");
        let receipt_file: BuildPath = Build::output_path(builder, "receipt.txt");
        let done: OutputCompletion = Build::complete_artifact(builder, needed, receipt_file);
        transition done {
            OutputCompletion::Sealed { receipt } -> ok(builder),
            OutputCompletion::Retry { obligation, file } -> fail_out(builder, obligation)
        }
    }
    machine ok(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "all_outcomes" };
    }
    machine failed(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "wrong_outcome" };
    }
    machine fail_out(builder: @mutable BuildPlan, obligation: RequiredOutput) {
        Build::fail_artifact(builder, obligation, "missing receipt");
    }
}
"#,
            ),
        ],
    );
    let entry_path = scratch_directory.path().join("app/build.omg");
    let tool_path = build_tool(scratch_directory.path(), "packer");
    let host_profile = target::TargetProfile::host_if_supported().unwrap();

    // 1. Without --allow ProgramLaunch ceiling, entry is refused before running.
    let no_ceiling_diagnostics = open_products(
        ProjectInput::Staged(&entry_path),
        &[host_profile],
        true,
        false,
        &scratch_directory.path().join("out-no-ceiling"),
        RootBuildInputs::default(),
    )
    .err()
    .expect("missing ProgramLaunch ceiling must refuse before entry");
    assert!(
        no_ceiling_diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("ProgramLaunch")
                && diagnostic.message.contains("without permission")),
        "{no_ceiling_diagnostics:?}"
    );

    // 2. Pin executable into ProgramLaunchTable directly (embedding API), then
    // overwrite the host file on disk BEFORE running the Build.
    let mut launch_table = ProgramLaunchTable::new();
    launch_table
        .bind(
            "/tools/packer".into(),
            &tool_path,
            vec![b"input.txt".to_vec()],
            vec![b"receipt.txt".to_vec()],
            Some(Duration::from_secs(5)),
        )
        .unwrap();
    launch_table
        .bind(
            "/tools/short".into(),
            &tool_path,
            vec![],
            vec![],
            Some(Duration::from_millis(150)),
        )
        .unwrap();
    // Overwrite host file after grant creation; pinned bytes must still run!
    fs::write(&tool_path, b"replaced-after-grant").unwrap();

    let capture = package_compilation::BuildSourceCaptureRequest::new([
        (
            b"build.omg".to_vec(),
            package_compilation::BuildSourceCaptureObligation::Required,
        ),
        (
            b"input.txt".to_vec(),
            package_compilation::BuildSourceCaptureObligation::Required,
        ),
    ])
    .unwrap();
    let products = open_products(
        ProjectInput::Staged(&entry_path),
        &[host_profile],
        true,
        false,
        &scratch_directory.path().join("out-ok"),
        RootBuildInputs {
            snapshot: Some(BuildSnapshotRequest::scoped(Vec::new(), capture)),
            programs: BuildProgramInvocation {
                allow: true,
                worker: Some(omega_executable_path().into()),
                table: launch_table,
            },
            ..Default::default()
        },
    )
    .unwrap();
    let evaluated = products.select(host_profile).unwrap().evaluated();
    assert_eq!(
        extract_package_name(evaluated.configuration.project_declaration.as_ref()),
        "all_outcomes"
    );
    let staged = evaluated
        .configuration
        .observation_summary
        .as_ref()
        .unwrap()
        .staged_output_tree()
        .unwrap();
    assert_eq!(
        staged.sealed_entry(b"receipt.txt").unwrap().kind(),
        project_build::build_execution::BuildStagedOutputEntryKind::File {
            bytes: b"packed",
            executable: false,
        }
    );
}

#[test]
fn ungranted_literal_and_computed_paths_fail_at_call_preserve_writes_and_skip_untaken_branch() {
    configure_library();
    let scratch_directory = TemporaryDirectory::create("path-launch-runtime", false).unwrap();
    let app_directory = scratch_directory.path().join("app");
    let live_output_directory = scratch_directory.path().join("live_out");
    fs::create_dir_all(&app_directory).unwrap();
    fs::create_dir_all(&live_output_directory).unwrap();
    let tool_path = build_tool(scratch_directory.path(), "tool");
    let host_profile = target::TargetProfile::host_if_supported().unwrap();

    let system_library_path = project::library_root_directory().join("system");
    let system_library = package_manager::project::BuildLibraryRequest {
        alias: package_compilation::build_declarations::ProjectName::parse("system").unwrap(),
        source: package_compilation::build_declarations::BuildDependencySource::Path(
            system_library_path.to_str().unwrap().into(),
        ),
        max_reach: semantic_vocabulary::dependency_reach::DependencyReach::from_checked_services(
            [
                "FilesystemContentRead",
                "FilesystemContentWrite",
                "FilesystemMetadataMutation",
                "FilesystemNamespaceMutation",
            ]
            .map(|service_name| {
                format!(
                    r"trait-application(declaration(nominal\(toolchain-owner\,path\({service_name}\)\)),arguments(),lifetimes())"
                )
            }),
        ),
    };

    let run_case = |label: &str, build_source: &str, grant_packer: bool| {
        let entry_path = app_directory.join("build.omg");
        fs::write(&entry_path, build_source).unwrap();
        let mut mappings = DirectoryMappings::default();
        mappings
            .grant(&live_output_directory, "/out", DirectoryAccess::ReadWrite)
            .unwrap();
        let mut launch_table = ProgramLaunchTable::new();
        if grant_packer {
            launch_table
                .bind(
                    "/tools/packer".into(),
                    &tool_path,
                    vec![],
                    vec![],
                    Some(Duration::from_secs(5)),
                )
                .unwrap();
        }
        open_products(
            ProjectInput::WithBuildLibraries {
                file: &entry_path,
                libraries: std::slice::from_ref(&system_library),
            },
            &[host_profile],
            true,
            false,
            &scratch_directory.path().join(format!("build-{label}")),
            RootBuildInputs {
                snapshot: Some(
                    BuildSnapshotRequest::for_activation(false).with_directories(mappings),
                ),
                programs: BuildProgramInvocation {
                    allow: true,
                    worker: Some(omega_executable_path().into()),
                    table: launch_table,
                },
                ..Default::default()
            },
        )
    };

    // 1. Untaken branch calling ungranted literal and computed paths performs NO lookup.
    let untaken_products = run_case(
        "untaken",
        r#"use {omega}/build/program.omg;
machine build(builder: @mutable BuildPlan) blocks? {
    let take_branch: bool8 = false;
    transition take_branch {
        true -> blocks? untaken(builder),
        false -> ok(builder)
    }
    machine untaken(builder: @mutable BuildPlan) blocks? {
        let args: [@[u8]; 1] = ["tag-exit"];
        _ = blocks? |program|::launch_program("/tools/never_granted", @args[..]);
        builder.product = BuildProduct::Package { name: "bad" };
    }
    machine ok(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "skipped_untaken" };
    }
}
"#,
        false,
    )
    .unwrap();
    assert_eq!(
        extract_package_name(
            untaken_products
                .select(host_profile)
                .unwrap()
                .evaluated()
                .configuration
                .project_declaration
                .as_ref()
        ),
        "skipped_untaken"
    );

    // 2 & 3. Literal and computed ungranted paths fail at the executed call and preserve live writes.
    for (label, output_filename, expected_bytes, path_setup, path_expr, expected_path) in [
        (
            "literal",
            "before_literal.txt",
            "kept_literal",
            "",
            "\"/tools/missing_literal\"",
            "/tools/missing_literal",
        ),
        (
            "computed",
            "before_computed.txt",
            "kept_computed",
            "    mutable path_buf: [u8; 8] = [47u8, 116u8, 111u8, 111u8, 108u8, 115u8, 47u8, 120u8];\n    path_buf[7] = 121u8;\n",
            "@path_buf[..]",
            "/tools/y",
        ),
    ] {
        let build_source = format!(
            r#"use {{omega}}/build/program.omg;
use {{system}}/filesystem/filesystem.omg as files;
use {{system}}/filesystem/filesystem_host.omg as paths;
machine build(builder: @mutable BuildPlan) blocks? terminates? {{
    _ = blocks? |files|::Filesystem::write_all("/out/{output_filename}" as + |paths|::Path, "{expected_bytes}");
{path_setup}    let args: [@[u8]; 1] = ["tag-exit"];
    _ = blocks? |program|::launch_program({path_expr}, @args[..]);
    builder.product = BuildProduct::Package {{ name: "unreachable" }};
}}
"#
        );
        let diagnostics = run_case(label, &build_source, true)
            .err()
            .unwrap_or_else(|| panic!("{label} ungranted path must fail at runtime"));
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.message.contains("build")
                    && diagnostic.message.contains(expected_path)),
            "{diagnostics:?}"
        );
        assert_eq!(
            fs::read(live_output_directory.join(output_filename)).unwrap(),
            expected_bytes.as_bytes()
        );
    }
}

#[test]
fn staged_subset_delegation_remapped_child_ungranted_sibling_grandchild_and_unreadable_lock() {
    let scratch_directory = project::stage(
        "staged-program-delegation",
        &[
            ("host_tools/note.txt", "readonly-note"),
            ("parent/main.omg", "public machine answer() -> u32 { 1u32 }"),
            ("parent/input.txt", "hello"),
            (
                "textures/main.omg",
                "public machine answer() -> u32 { 1u32 }",
            ),
            (
                "sibling/main.omg",
                "public machine answer() -> u32 { 1u32 }",
            ),
            (
                "grandchild/main.omg",
                "public machine answer() -> u32 { 1u32 }",
            ),
            ("benign/main.omg", "public machine ok() -> u32 { 1u32 }"),
            (
                "benign/build.omg",
                r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "benign" };
}"#,
            ),
        ],
    );
    let root = scratch_directory.path();
    let parent_directory = root.join("parent");
    let textures_directory = root.join("textures");
    let sibling_directory = root.join("sibling");
    let grandchild_directory = root.join("grandchild");
    let tools_directory = root.join("host_tools");
    let benign_directory = root.join("benign");

    let _packer = build_tool(&tools_directory, "packer");
    let _shader = build_tool(&tools_directory, "shader");

    // 1. Benign staged `omega build` beside an unreadable/corrupt omega.lock must succeed.
    fs::create_dir(benign_directory.join("omega.lock")).unwrap();
    let benign_output = run_omega(&benign_directory, &["build", "build.omg"]);
    assert!(
        benign_output.status.success(),
        "{}",
        format_output(&benign_output)
    );

    let dir_map = format!("{}::/tools", tools_directory.display());
    let run_parent_build = |extra_inputs: &[&str]| {
        let mut arguments = vec!["build"];
        arguments.extend_from_slice(extra_inputs);
        arguments.extend([
            "--build-directories-readonly",
            &dir_map,
            "--allow",
            "ProgramLaunch",
            "build.omg",
        ]);
        run_omega(&parent_directory, &arguments)
    };
    let parent_inputs = [
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
        "--build-input",
        "input.txt",
    ];
    let delegating_parent_build = r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    let delegated: [@[u8]; 1] = ["/tools/packer"];
    let opts: DependencyOptions = |dependency|::remap_directory(
        builder,
        |dependency|::with_programs(builder, @delegated[..]),
        "/tools",
        "/sdk"
    );
    let child: DependencyRegistration = Build::dependency(builder, Source::Path { location: "../textures" }, opts);
    suspends? Build::prepare_dependency(builder, child);
    builder.product = BuildProduct::Package { name: "parent" };
}"#;

    // 2. Delegated subset + directory remap `/tools` -> `/sdk` without any omega.lock!
    project::write(
        &textures_directory,
        &[(
            "build.omg",
            &launch_and_check_exit_build(
                "/sdk/packer",
                r#"[@[u8]; 4] = ["args", "", "two words", "last"]"#,
                47,
                "textures",
                "textures_failed",
            ),
        )],
    );
    project::write(&parent_directory, &[("build.omg", delegating_parent_build)]);
    let staged_output = run_parent_build(&parent_inputs);
    assert!(
        staged_output.status.success(),
        "{}",
        format_output(&staged_output)
    );
    assert!(!parent_directory.join("omega.lock").exists());

    // 3. Remapped child trying to call the un-delegated `/sdk/shader` fails at runtime!
    project::write(
        &textures_directory,
        &[(
            "build.omg",
            r#"use {omega}/build/program.omg;
machine build(builder: @mutable BuildPlan) blocks? {
    let args: [@[u8]; 1] = ["tag-exit"];
    _ = blocks? |program|::launch_program("/sdk/shader", @args[..]);
    builder.product = BuildProduct::Package { name: "textures" };
}"#,
        )],
    );
    let ungranted_subset = run_parent_build(&parent_inputs);
    assert!(!ungranted_subset.status.success());
    assert!(format_output(&ungranted_subset).contains("/sdk/shader"));

    // 4. Ungranted sibling (even with a read-only directory remap `/tools -> /sdk`!) gets NO launch grant.
    project::write(
        &sibling_directory,
        &[(
            "build.omg",
            r#"use {omega}/build/program.omg;
machine build(builder: @mutable BuildPlan) blocks? {
    let args: [@[u8]; 1] = ["tag-exit"];
    _ = blocks? |program|::launch_program("/sdk/packer", @args[..]);
    builder.product = BuildProduct::Package { name: "sibling" };
}"#,
        )],
    );
    project::write(
        &parent_directory,
        &[(
            "build.omg",
            r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    let only_remap: DependencyOptions = |dependency|::remap_directory(builder, DependencyOptions {}, "/tools", "/sdk");
    let sib: DependencyRegistration = Build::dependency(builder, Source::Path { location: "../sibling" }, only_remap);
    suspends? Build::prepare_dependency(builder, sib);
    builder.product = BuildProduct::Package { name: "parent" };
}"#,
        )],
    );
    let ungranted_sibling = run_parent_build(&[]);
    let sibling_report = format_output(&ungranted_sibling);
    assert!(
        !ungranted_sibling.status.success()
            && sibling_report.contains("ProgramLaunch")
            && sibling_report.contains("without permission"),
        "{sibling_report}"
    );

    // 5. Parent delegating a path it does not hold is rejected at registration.
    project::write(
        &parent_directory,
        &[(
            "build.omg",
            r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    let missing: [@[u8]; 1] = ["/tools/not_held"];
    let opts: DependencyOptions = |dependency|::with_programs(builder, @missing[..]);
    let sib: DependencyRegistration = Build::dependency(builder, Source::Path { location: "../sibling" }, opts);
    suspends? Build::prepare_dependency(builder, sib);
    builder.product = BuildProduct::Package { name: "parent" };
}"#,
        )],
    );
    let unheld_output = run_parent_build(&[]);
    assert!(
        !unheld_output.status.success()
            && format_output(&unheld_output).contains("/tools/not_held"),
        "{}",
        format_output(&unheld_output)
    );

    // 6. Grandchild: missing grandchild delegation is denied; explicit child->grandchild delegation succeeds!
    project::write(
        &grandchild_directory,
        &[(
            "build.omg",
            &launch_and_check_exit_build(
                "/sdk/packer",
                r#"[@[u8]; 2] = ["tag-exit", "0"]"#,
                0,
                "grandchild",
                "grandchild_fail",
            ),
        )],
    );
    project::write(
        &textures_directory,
        &[(
            "build.omg",
            r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    let gc: DependencyRegistration = Build::dependency(builder, Source::Path { location: "../grandchild" });
    suspends? Build::prepare_dependency(builder, gc);
    builder.product = BuildProduct::Package { name: "textures" };
}"#,
        )],
    );
    project::write(&parent_directory, &[("build.omg", delegating_parent_build)]);
    let missing_grandchild = run_parent_build(&[]);
    let grandchild_report = format_output(&missing_grandchild);
    assert!(
        !missing_grandchild.status.success()
            && grandchild_report.contains("ProgramLaunch")
            && grandchild_report.contains("without permission"),
        "{grandchild_report}"
    );

    // Now child explicitly delegates its own remapped `/sdk/packer` to grandchild -> succeeds!
    project::write(
        &textures_directory,
        &[(
            "build.omg",
            r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    let forward: [@[u8]; 1] = ["/sdk/packer"];
    let opts: DependencyOptions = |dependency|::with_programs(builder, @forward[..]);
    let gc: DependencyRegistration = Build::dependency(builder, Source::Path { location: "../grandchild" }, opts);
    suspends? Build::prepare_dependency(builder, gc);
    builder.product = BuildProduct::Package { name: "textures" };
}"#,
        )],
    );
    let granted_grandchild = run_parent_build(&[]);
    assert!(
        granted_grandchild.status.success(),
        "{}",
        format_output(&granted_grandchild)
    );
}

#[test]
fn version_4_install_update_review_records_and_enforces_path_based_program_grants() {
    configure_library();
    let app_build = launch_and_check_exit_build(
        "/tools/packer",
        r#"[@[u8]; 4] = ["args", "", "two words", "last"]"#,
        47,
        "launched",
        "launch_failed",
    );
    let scratch_directory = project::stage(
        "v4-program-review",
        &[
            ("app/main.omg", "public machine answer() -> u32 { 47u32 }"),
            ("app/build.omg", &app_build),
        ],
    );
    let app_directory = scratch_directory.path().join("app");
    let entry_path = app_directory.join("build.omg");
    let tools_directory = scratch_directory.path().join("tools");
    fs::create_dir(&tools_directory).unwrap();
    let tool_path = build_tool(&tools_directory, "packer");
    let directory_map = format!("{}::/tools", tools_directory.display());
    let host_profile = target::TargetProfile::host_if_supported().unwrap();

    // Direct embedding consent check via `prepare` / `interpret`.
    let source = package_manager::operations::begin_local_project_preparation(
        &entry_path,
        &[host_profile],
        true,
    )
    .unwrap()
    .acquire_root()
    .unwrap();
    let make_programs = || {
        let mut launch_table = ProgramLaunchTable::new();
        launch_table
            .bind("/tools/packer".into(), &tool_path, vec![], vec![], None)
            .unwrap();
        BuildProgramInvocation {
            allow: true,
            worker: Some(omega_executable_path().into()),
            table: launch_table,
        }
    };
    let prepare_with = |programs, accepted: Option<RestrictedBuildRequest>| {
        prepare(
            PlanningRequest {
                root: &entry_path,
                sources: PlanningSources::Captured(source.source_capture()),
                execution: package_compilation::BuildExecutionInputs {
                    profile: Some(host_profile),
                    programs,
                    restricted_grants: accepted.map(|request| {
                        Box::new(Accepted(request)) as Box<dyn RestrictedBuildGrants>
                    }),
                    ..Default::default()
                },
                artifact_only: false,
            },
            Default::default(),
            Default::default(),
        )
    };
    let project_build::build_execution::CompileFailure::BuildConsentRequired { requests, .. } =
        prepare_with(make_programs(), None)
            .err()
            .expect("unreviewed v4 grant must stop at consent boundary")
    else {
        panic!("expected BuildConsentRequired");
    };
    let [request] = requests.as_slice() else {
        panic!("unexpected requests: {requests:?}");
    };
    assert!(matches!(
        request.operation(),
        RestrictedBuildOperation::ProgramLaunch(row) if &*row.logical_path == "/tools/packer"
    ));
    let approved = prepare_with(make_programs(), Some(request.clone())).unwrap();
    let interpretation = interpret(approved, &mut ()).unwrap();
    assert_eq!(
        extract_package_name(interpretation.returned().declaration()),
        "launched"
    );

    // Version 4 CLI review -> accept build -> accept target -> publish omega.lock -> audit -> compile.
    let target_name = host_profile.target_name();
    let run_packages_command = |subcommand_and_args: &[&str]| {
        let mut arguments = vec![
            "packages",
            subcommand_and_args[0],
            "--allow",
            "ProgramLaunch",
            "--build-directories-readonly",
            &directory_map,
        ];
        arguments.extend_from_slice(&subcommand_and_args[1..]);
        run_omega(&app_directory, &arguments)
    };
    let pending_output = run_packages_command(&["update", "--target", target_name]);
    assert_eq!(
        pending_output.status.code(),
        Some(3),
        "{}",
        format_output(&pending_output)
    );
    let lock_path = app_directory.join("omega.lock");
    assert!(!lock_path.exists());
    let decision_path = app_directory.join("build/package-manager/review-build.txt");
    let draft_text = fs::read_to_string(&decision_path).unwrap();
    assert!(
        draft_text.contains("\"/tools/packer\"")
            && draft_text.contains("sha256")
            && draft_text.contains("timeout-ms")
            && draft_text.contains("decision build"),
        "{draft_text}"
    );

    // Tampering with displayed finding must reject on resume.
    fs::write(
        &decision_path,
        draft_text
            .replace("/tools/packer", "/tools/other")
            .replace(" pending\n", " accept\n"),
    )
    .unwrap();
    let forged_output = run_packages_command(&["update", "--resume"]);
    let forged_report = format_output(&forged_output);
    assert!(
        forged_output.status.code() != Some(0) && forged_report.contains("findings changed"),
        "{forged_report}"
    );

    // Accept build phase, then target phase, then publish lock.
    fs::write(
        &decision_path,
        draft_text.replace(" pending\n", " accept\n"),
    )
    .unwrap();
    let product_output = run_packages_command(&["update", "--resume"]);
    assert_eq!(
        product_output.status.code(),
        Some(3),
        "{}",
        format_output(&product_output)
    );
    assert!(!lock_path.exists());
    let target_document_path = app_directory
        .join("build/package-manager")
        .join(format!("review-{target_name}.txt"));
    let graph_text = fs::read_to_string(&target_document_path).unwrap();
    assert!(
        graph_text.contains("launched") && !graph_text.contains("launch_failed"),
        "{graph_text}"
    );
    fs::write(
        &target_document_path,
        graph_text.replace(" pending\n", " accept\n"),
    )
    .unwrap();
    let published_output = run_packages_command(&["update", "--resume"]);
    assert!(
        published_output.status.success(),
        "{}",
        format_output(&published_output)
    );
    let locked_bytes = fs::read(&lock_path).unwrap();

    let audit_output = run_packages_command(&["audit"]);
    assert!(
        audit_output.status.success(),
        "{}",
        format_output(&audit_output)
    );
    assert_eq!(fs::read(&lock_path).unwrap(), locked_bytes);

    // Version 4 compilation route consumes lock.
    let run_v4_check = || {
        run_omega(
            &app_directory,
            &[
                "--check",
                "--allow",
                "ProgramLaunch",
                "--build-directories-readonly",
                &directory_map,
                "build.omg",
            ],
        )
    };
    let unchanged_output = run_v4_check();
    assert!(
        unchanged_output.status.success(),
        "{}",
        format_output(&unchanged_output)
    );

    // Appending a byte to the executable changes its pinned sha256 -> v4 route refuses!
    {
        use std::io::Write;
        fs::OpenOptions::new()
            .append(true)
            .open(&tool_path)
            .unwrap()
            .write_all(&[0])
            .unwrap();
    }
    let changed_output = run_v4_check();
    assert!(
        !changed_output.status.success(),
        "changed executable reused old acceptance"
    );
    assert_eq!(fs::read(&lock_path).unwrap(), locked_bytes);
}
