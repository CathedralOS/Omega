// Integration tests for path-based Build program launch pinning, subset delegation, directory remapping, and version-4 review enforcement (`wiki/spec/build/program_launch.md`, `wiki/spec/packages/acceptance.md#restricted-build-acceptance`).
#![cfg(all(
    any(target_os = "linux", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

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

fn library_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library")
}

fn omega_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_omega"))
}

fn show(output: &Output) -> String {
    format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn run_omega(cwd: &Path, args: &[&str]) -> Output {
    Command::new(omega_bin())
        .current_dir(cwd)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .args(args)
        .output()
        .unwrap()
}

/// Build a native guest executable supporting modes:
/// - `args`: verifies `argv[2]==""`, `argv[3]=="two words"`, `argv[4]=="last"`, clean env; exits 47
/// - `copy-file`: reads `input.txt` (`"hello"`), verifies read-only, writes `receipt.txt` (`"packed"`), exits 47
/// - `tag-exit <N>`: exits with code N
/// - `abort`: terminates abnormally
/// - `never`: loops forever (for timeout)
/// - `descendant <marker>`: spawns detached sleeping child that would write `<marker>` after 300ms, exits 19
#[cfg(windows)]
fn build_tool(root: &Path, name: &str) -> PathBuf {
    let src = root.join(format!("{name}.rs"));
    let exe = root.join(format!("{name}.exe"));
    fs::write(
        &src,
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
        .arg(&exe)
        .arg(&src)
        .status()
        .unwrap();
    assert!(status.success(), "failed to compile Windows tool fixture");
    exe
}

#[cfg(target_os = "linux")]
fn build_tool(root: &Path, name: &str) -> PathBuf {
    let src = root.join(format!("{name}.c"));
    let exe = root.join(name);
    fs::write(
        &src,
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
        .arg(&src)
        .arg("-o")
        .arg(&exe)
        .status()
        .unwrap();
    assert!(
        status.success(),
        "failed to compile static Linux tool fixture"
    );
    exe
}

fn configure_library() {
    package_compilation::toolchain_library::configure(&library_root()).unwrap();
}

#[test]
fn path_based_launch_pins_image_checks_ceiling_and_handles_all_completion_outcomes() {
    configure_library();
    let temp = TemporaryDirectory::create("path-launch-core", false).unwrap();
    let app = temp.path().join("app");
    fs::create_dir(&app).unwrap();
    let entry = app.join("build.omg");
    fs::write(app.join("input.txt"), b"hello").unwrap();

    // Build exercises: args preservation, pinned image after disk replacement,
    // StartFailed (NUL arg), AbnormalExit, TimedOut, and descendant cleanup.
    fs::write(
        &entry,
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

    transition is_exit(r1, 47u32)
        && is_exit(r2, 47u32)
        && is_start_failed(r3)
        && is_abnormal(r4)
        && is_timed_out(r5)
        && is_exit(r6, 7u32)
    {
        true -> seal(builder),
        false -> failed(builder)
    }

    machine is_exit(r: |program|::RunResult, expected: u32) -> bool8 {
        transition r {
            |program|::RunResult::Exited { status } -> { status == expected },
            _ -> false
        }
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
    )
    .unwrap();

    let tool = build_tool(temp.path(), "packer");
    let profile = target::TargetProfile::host_if_supported().unwrap();

    // 1. Without --allow ProgramLaunch ceiling, entry is refused before running.
    let no_ceiling = open_products(
        ProjectInput::Staged(&entry),
        &[profile],
        true,
        false,
        &temp.path().join("out-no-ceiling"),
        RootBuildInputs::default(),
    )
    .err()
    .expect("missing ProgramLaunch ceiling must refuse before entry");
    assert!(
        no_ceiling.iter().any(
            |d| d.message.contains("ProgramLaunch") && d.message.contains("without permission")
        ),
        "{no_ceiling:?}"
    );

    // 2. Pin executable into ProgramLaunchTable directly (embedding API), then
    // overwrite the host file on disk BEFORE running the Build.
    let mut table = ProgramLaunchTable::new();
    table
        .bind(
            "/tools/packer".into(),
            &tool,
            vec![b"input.txt".to_vec()],
            vec![b"receipt.txt".to_vec()],
            Some(Duration::from_secs(5)),
        )
        .unwrap();
    table
        .bind(
            "/tools/short".into(),
            &tool,
            vec![],
            vec![],
            Some(Duration::from_millis(150)),
        )
        .unwrap();
    // Overwrite host file after grant creation; pinned bytes must still run!
    fs::write(&tool, b"replaced-after-grant").unwrap();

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
        ProjectInput::Staged(&entry),
        &[profile],
        true,
        false,
        &temp.path().join("out-ok"),
        RootBuildInputs {
            snapshot: Some(BuildSnapshotRequest::scoped(Vec::new(), capture)),
            programs: BuildProgramInvocation {
                allow: true,
                worker: Some(omega_bin()),
                bindings: Vec::new(),
                table,
            },
            ..Default::default()
        },
    )
    .unwrap();
    let evaluated = products.select(profile).unwrap().evaluated();
    let Some(BuildDeclaration::Package(pkg)) = &evaluated.configuration.project_declaration else {
        panic!("expected package");
    };
    assert_eq!(pkg.name.as_str(), "all_outcomes");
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
    let temp = TemporaryDirectory::create("path-launch-runtime", false).unwrap();
    let app = temp.path().join("app");
    let out_dir = temp.path().join("live_out");
    fs::create_dir_all(&app).unwrap();
    fs::create_dir_all(&out_dir).unwrap();
    let tool = build_tool(temp.path(), "tool");
    let profile = target::TargetProfile::host_if_supported().unwrap();

    let system_path = library_root().join("system");
    let system_lib = package_manager::project::BuildLibraryRequest {
        alias: package_compilation::build_declarations::ProjectName::parse("system").unwrap(),
        source: package_compilation::build_declarations::BuildDependencySource::Path(
            system_path.to_str().unwrap().to_owned(),
        ),
        max_reach: semantic_vocabulary::dependency_reach::DependencyReach::from_checked_services(
            [
                "FilesystemContentRead",
                "FilesystemContentWrite",
                "FilesystemMetadataMutation",
                "FilesystemNamespaceMutation",
            ]
            .map(|name| {
                format!(
                    r"trait-application(declaration(nominal\(toolchain-owner\,path\({name}\)\)),arguments(),lifetimes())"
                )
            }),
        ),
    };

    let run_case = |label: &str, build_src: &str, grant_packer: bool| {
        let entry = app.join("build.omg");
        fs::write(&entry, build_src).unwrap();
        let mut dirs = DirectoryMappings::default();
        dirs.grant(&out_dir, "/out", DirectoryAccess::ReadWrite)
            .unwrap();
        let mut table = ProgramLaunchTable::new();
        if grant_packer {
            table
                .bind(
                    "/tools/packer".into(),
                    &tool,
                    vec![],
                    vec![],
                    Some(Duration::from_secs(5)),
                )
                .unwrap();
        }
        open_products(
            ProjectInput::WithBuildLibraries {
                file: &entry,
                libraries: std::slice::from_ref(&system_lib),
            },
            &[profile],
            true,
            false,
            &temp.path().join(format!("build-{label}")),
            RootBuildInputs {
                snapshot: Some(BuildSnapshotRequest::for_activation(false).with_directories(dirs)),
                programs: BuildProgramInvocation {
                    allow: true,
                    worker: Some(omega_bin()),
                    bindings: Vec::new(),
                    table,
                },
                ..Default::default()
            },
        )
    };

    // 1. Untaken branch calling ungranted literal and computed paths performs NO lookup.
    let untaken = run_case(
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
    let Some(BuildDeclaration::Package(pkg)) = &untaken
        .select(profile)
        .unwrap()
        .evaluated()
        .configuration
        .project_declaration
    else {
        panic!("expected package");
    };
    assert_eq!(pkg.name.as_str(), "skipped_untaken");

    // 2. Literal ungranted path fails at the executed call and preserves earlier live write.
    let literal_err = run_case(
        "literal",
        r#"use {omega}/build/program.omg;
use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;
machine build(builder: @mutable BuildPlan) blocks? terminates? {
    _ = blocks? |files|::Filesystem::write_all("/out/before_literal.txt" as + |paths|::Path, "kept_literal");
    let args: [@[u8]; 1] = ["tag-exit"];
    _ = blocks? |program|::launch_program("/tools/missing_literal", @args[..]);
    builder.product = BuildProduct::Package { name: "unreachable" };
}
"#,
        true,
    )
    .err()
    .expect("literal ungranted path must fail at runtime");
    assert!(
        literal_err.iter().any(|d| {
            d.message.contains("build") && d.message.contains("/tools/missing_literal")
        }),
        "{literal_err:?}"
    );
    assert_eq!(
        fs::read(out_dir.join("before_literal.txt")).unwrap(),
        b"kept_literal"
    );

    // 3. Computed ungranted path fails at the executed call and preserves earlier live write.
    let computed_err = run_case(
        "computed",
        r#"use {omega}/build/program.omg;
use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;
machine build(builder: @mutable BuildPlan) blocks? terminates? {
    _ = blocks? |files|::Filesystem::write_all("/out/before_computed.txt" as + |paths|::Path, "kept_computed");
    mutable path_buf: [u8; 8] = [47u8, 116u8, 111u8, 111u8, 108u8, 115u8, 47u8, 120u8];
    path_buf[7] = 121u8;
    let args: [@[u8]; 1] = ["tag-exit"];
    _ = blocks? |program|::launch_program(@path_buf[..], @args[..]);
    builder.product = BuildProduct::Package { name: "unreachable" };
}
"#,
        true,
    )
    .err()
    .expect("computed ungranted path must fail at runtime");
    assert!(
        computed_err
            .iter()
            .any(|d| d.message.contains("build") && d.message.contains("/tools/y")),
        "{computed_err:?}"
    );
    assert_eq!(
        fs::read(out_dir.join("before_computed.txt")).unwrap(),
        b"kept_computed"
    );
}

#[test]
fn staged_subset_delegation_remapped_child_ungranted_sibling_grandchild_and_unreadable_lock() {
    let temp = TemporaryDirectory::create("staged-program-delegation", false).unwrap();
    let root = temp.path();
    let parent = root.join("parent");
    let textures = root.join("textures");
    let sibling = root.join("sibling");
    let grandchild = root.join("grandchild");
    let tools_dir = root.join("host_tools");
    for dir in [&parent, &textures, &sibling, &grandchild, &tools_dir] {
        fs::create_dir_all(dir).unwrap();
    }
    fs::write(tools_dir.join("note.txt"), b"readonly-note").unwrap();
    for dir in [&parent, &textures, &sibling, &grandchild] {
        fs::write(
            dir.join("main.omg"),
            "public machine answer() -> u32 { 1u32 }",
        )
        .unwrap();
    }
    fs::write(parent.join("input.txt"), b"hello").unwrap();

    let packer = build_tool(root, "packer");
    let shader = build_tool(root, "shader");

    // 1. Benign staged `omega build` beside an unreadable/corrupt omega.lock must succeed.
    let benign = root.join("benign");
    fs::create_dir_all(&benign).unwrap();
    fs::write(
        benign.join("main.omg"),
        "public machine ok() -> u32 { 1u32 }",
    )
    .unwrap();
    fs::write(
        benign.join("build.omg"),
        r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "benign" };
}"#,
    )
    .unwrap();
    // Place an unreadable lock (a directory named omega.lock cannot be read as a file).
    fs::create_dir(benign.join("omega.lock")).unwrap();
    let benign_out = run_omega(&benign, &["build", "build.omg"]);
    assert!(benign_out.status.success(), "{}", show(&benign_out));

    // 2. Delegated subset + directory remap `/tools` -> `/sdk` without any omega.lock!
    // Parent holds `/tools/packer` and `/tools/shader`, delegates ONLY `["/tools/packer"]`
    // remapped `/tools -> /sdk` to `textures`.
    fs::write(
        textures.join("build.omg"),
        r#"use {omega}/build/program.omg;
machine build(builder: @mutable BuildPlan) blocks? {
    let args: [@[u8]; 1] = ["copy-file"];
    let result: |program|::RunResult = blocks? |program|::launch_program("/sdk/packer", @args[..]);
    transition result {
        |program|::RunResult::Exited { status } -> check(builder, status),
        _ -> failed(builder)
    }
    machine check(builder: @mutable BuildPlan, status: u32) {
        transition status {
            47u32 -> ok(builder),
            _ -> failed(builder)
        }
    }
    machine ok(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "textures" }; }
    machine failed(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "textures_failed" }; }
}"#,
    )
    .unwrap();
    fs::write(
        parent.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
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
    let needed: RequiredOutput = Build::require_artifact(builder, "receipt.txt");
    let receipt_file: BuildPath = Build::output_path(builder, "receipt.txt");
    let result: OutputCompletion = Build::complete_artifact(builder, needed, receipt_file);
    transition result {
        OutputCompletion::Sealed { receipt } -> installed(builder),
        OutputCompletion::Retry { obligation, file } -> failed(builder, obligation)
    }
    machine installed(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "parent" }; }
    machine failed(builder: @mutable BuildPlan, obligation: RequiredOutput) {
        Build::fail_artifact(builder, obligation, "missing delegated output");
    }
}"#,
    )
    .unwrap();

    let packer_str = packer.to_str().unwrap();
    let shader_str = shader.to_str().unwrap();
    let dir_map = format!("{}::/tools", tools_dir.display());
    let staged_ok = run_omega(
        &parent,
        &[
            "build",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "--build-input",
            "input.txt",
            "--build-directories-readonly",
            &dir_map,
            "--allow",
            "ProgramLaunch",
            "--program",
            "/tools/packer",
            packer_str,
            "--program-read",
            "input.txt",
            "--program-write",
            "receipt.txt",
            "--program",
            "/tools/shader",
            shader_str,
            "build.omg",
        ],
    );
    assert!(staged_ok.status.success(), "{}", show(&staged_ok));
    assert!(!parent.join("omega.lock").exists());
    let stdout = String::from_utf8_lossy(&staged_ok.stdout);
    let published = stdout
        .lines()
        .find_map(|line| line.strip_prefix("published completed build outputs to "))
        .unwrap_or_else(|| panic!("expected published outputs: {}", show(&staged_ok)));
    assert_eq!(
        fs::read(Path::new(published).join("files/receipt.txt")).unwrap(),
        b"packed"
    );

    // 3. Remapped child trying to call the un-delegated `/sdk/shader` fails at runtime!
    fs::write(
        textures.join("build.omg"),
        r#"use {omega}/build/program.omg;
machine build(builder: @mutable BuildPlan) blocks? {
    let args: [@[u8]; 1] = ["tag-exit"];
    _ = blocks? |program|::launch_program("/sdk/shader", @args[..]);
    builder.product = BuildProduct::Package { name: "textures" };
}"#,
    )
    .unwrap();
    let ungranted_subset = run_omega(
        &parent,
        &[
            "build",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "--build-input",
            "input.txt",
            "--allow",
            "ProgramLaunch",
            "--program",
            "/tools/packer",
            packer_str,
            "--program-read",
            "input.txt",
            "--program-write",
            "receipt.txt",
            "--program",
            "/tools/shader",
            shader_str,
            "build.omg",
        ],
    );
    assert!(!ungranted_subset.status.success());
    let msg = show(&ungranted_subset);
    assert!(msg.contains("/sdk/shader"), "{msg}");

    // 4. Ungranted sibling (even with a read-only directory remap `/tools -> /sdk`!) gets NO launch grant.
    fs::write(
        sibling.join("build.omg"),
        r#"use {omega}/build/program.omg;
machine build(builder: @mutable BuildPlan) blocks? {
    let args: [@[u8]; 1] = ["tag-exit"];
    _ = blocks? |program|::launch_program("/sdk/packer", @args[..]);
    builder.product = BuildProduct::Package { name: "sibling" };
}"#,
    )
    .unwrap();
    fs::write(
        parent.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    let only_remap: DependencyOptions = |dependency|::remap_directory(
        builder,
        DependencyOptions {},
        "/tools",
        "/sdk"
    );
    let sib: DependencyRegistration = Build::dependency(builder, Source::Path { location: "../sibling" }, only_remap);
    suspends? Build::prepare_dependency(builder, sib);
    builder.product = BuildProduct::Package { name: "parent" };
}"#,
    )
    .unwrap();
    let ungranted_sibling = run_omega(
        &parent,
        &[
            "build",
            "--build-directories-readonly",
            &dir_map,
            "--allow",
            "ProgramLaunch",
            "--program",
            "/tools/packer",
            packer_str,
            "build.omg",
        ],
    );
    assert!(!ungranted_sibling.status.success());
    let msg = show(&ungranted_sibling);
    assert!(
        msg.contains("ProgramLaunch") && msg.contains("without permission"),
        "{msg}"
    );

    // 5. Parent delegating a path it does not hold is rejected at registration.
    fs::write(
        parent.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    let missing: [@[u8]; 1] = ["/tools/not_held"];
    let opts: DependencyOptions = |dependency|::with_programs(builder, @missing[..]);
    let sib: DependencyRegistration = Build::dependency(builder, Source::Path { location: "../sibling" }, opts);
    suspends? Build::prepare_dependency(builder, sib);
    builder.product = BuildProduct::Package { name: "parent" };
}"#,
    )
    .unwrap();
    let unheld = run_omega(
        &parent,
        &[
            "build",
            "--allow",
            "ProgramLaunch",
            "--program",
            "/tools/packer",
            packer_str,
            "build.omg",
        ],
    );
    assert!(!unheld.status.success());
    let msg = show(&unheld);
    assert!(msg.contains("/tools/not_held"), "{msg}");

    // 6. Grandchild: missing grandchild delegation is denied; explicit child->grandchild delegation succeeds!
    fs::write(
        grandchild.join("build.omg"),
        r#"use {omega}/build/program.omg;
machine build(builder: @mutable BuildPlan) blocks? {
    let args: [@[u8]; 2] = ["tag-exit", "0"];
    let r: |program|::RunResult = blocks? |program|::launch_program("/sdk/packer", @args[..]);
    transition r {
        |program|::RunResult::Exited { status } -> check(builder, status),
        _ -> fail(builder)
    }
    machine check(builder: @mutable BuildPlan, status: u32) {
        transition status { 0u32 -> ok(builder), _ -> fail(builder) }
    }
    machine ok(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "grandchild" }; }
    machine fail(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "grandchild_fail" }; }
}"#,
    )
    .unwrap();
    fs::write(
        textures.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    let gc: DependencyRegistration = Build::dependency(builder, Source::Path { location: "../grandchild" });
    suspends? Build::prepare_dependency(builder, gc);
    builder.product = BuildProduct::Package { name: "textures" };
}"#,
    )
    .unwrap();
    fs::write(
        parent.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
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
}"#,
    )
    .unwrap();
    let missing_grandchild = run_omega(
        &parent,
        &[
            "build",
            "--allow",
            "ProgramLaunch",
            "--program",
            "/tools/packer",
            packer_str,
            "build.omg",
        ],
    );
    assert!(!missing_grandchild.status.success());
    let msg = show(&missing_grandchild);
    assert!(
        msg.contains("ProgramLaunch") && msg.contains("without permission"),
        "{msg}"
    );

    // Now child explicitly delegates its own remapped `/sdk/packer` to grandchild -> succeeds!
    fs::write(
        textures.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    let forward: [@[u8]; 1] = ["/sdk/packer"];
    let opts: DependencyOptions = |dependency|::with_programs(builder, @forward[..]);
    let gc: DependencyRegistration = Build::dependency(
        builder,
        Source::Path { location: "../grandchild" },
        opts
    );
    suspends? Build::prepare_dependency(builder, gc);
    builder.product = BuildProduct::Package { name: "textures" };
}"#,
    )
    .unwrap();
    let granted_grandchild = run_omega(
        &parent,
        &[
            "build",
            "--allow",
            "ProgramLaunch",
            "--program",
            "/tools/packer",
            packer_str,
            "build.omg",
        ],
    );
    assert!(
        granted_grandchild.status.success(),
        "{}",
        show(&granted_grandchild)
    );
}

#[test]
fn version_4_install_update_review_records_and_enforces_path_based_program_grants() {
    configure_library();
    let temp = TemporaryDirectory::create("v4-program-review", false).unwrap();
    let app = temp.path().join("app");
    fs::create_dir(&app).unwrap();
    let entry = app.join("build.omg");
    fs::write(
        app.join("main.omg"),
        "public machine answer() -> u32 { 47u32 }",
    )
    .unwrap();
    fs::write(
        &entry,
        r#"use {omega}/build/program.omg;
machine build(builder: @mutable BuildPlan) blocks? {
    let args: [@[u8]; 4] = ["args", "", "two words", "last"];
    let outcome: |program|::RunResult = blocks? |program|::launch_program("/tools/packer", @args[..]);
    transition outcome {
        |program|::RunResult::Exited { status } -> check(builder, status),
        _ -> failed(builder)
    }
    machine check(builder: @mutable BuildPlan, status: u32) {
        transition status { 47u32 -> ok(builder), _ -> failed(builder) }
    }
    machine ok(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "launched" }; }
    machine failed(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "launch_failed" }; }
}"#,
    )
    .unwrap();

    let tool = build_tool(temp.path(), "packer");
    let tool_str = tool.to_str().unwrap();
    let profile = target::TargetProfile::host_if_supported().unwrap();

    // Direct embedding consent check via `prepare` / `interpret`.
    let source =
        package_manager::operations::begin_local_project_preparation(&entry, &[profile], true)
            .unwrap()
            .acquire_root()
            .unwrap();
    let make_programs = || {
        let mut table = ProgramLaunchTable::new();
        table
            .bind("/tools/packer".into(), &tool, vec![], vec![], None)
            .unwrap();
        BuildProgramInvocation {
            allow: true,
            worker: Some(omega_bin()),
            bindings: Vec::new(),
            table,
        }
    };
    let prepare_with = |programs, accepted: Option<RestrictedBuildRequest>| {
        prepare(
            PlanningRequest {
                root: &entry,
                sources: PlanningSources::Captured(source.source_capture()),
                execution: package_compilation::BuildExecutionInputs {
                    profile: Some(profile),
                    programs,
                    restricted_grants: accepted
                        .map(|req| Box::new(Accepted(req)) as Box<dyn RestrictedBuildGrants>),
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
        RestrictedBuildOperation::ProgramLaunch(row) if row.logical_path == "/tools/packer"
    ));
    let approved = prepare_with(make_programs(), Some(request.clone())).unwrap();
    let result = interpret(approved, &mut ()).unwrap();
    let Some(BuildDeclaration::Package(pkg)) = result.returned().declaration() else {
        panic!("expected package");
    };
    assert_eq!(pkg.name.as_str(), "launched");

    // Version 4 CLI review -> accept build -> accept target -> publish omega.lock -> audit -> compile.
    let target_name = profile.target_name();
    let pkg_cmd = |extra: &[&str]| {
        let mut args = vec![
            "packages",
            extra[0],
            "--allow",
            "ProgramLaunch",
            "--program",
            "/tools/packer",
            tool_str,
        ];
        args.extend_from_slice(&extra[1..]);
        run_omega(&app, &args)
    };
    let pending = pkg_cmd(&["update", "--target", target_name]);
    assert_eq!(pending.status.code(), Some(3), "{}", show(&pending));
    let lock = app.join("omega.lock");
    assert!(!lock.exists());
    let decision = app.join("build/package-manager/review-build.txt");
    let draft = fs::read_to_string(&decision).unwrap();
    assert!(
        draft.contains("\"/tools/packer\"")
            && draft.contains("sha256")
            && draft.contains("timeout-ms")
            && draft.contains("decision build"),
        "{draft}"
    );

    // Tampering with displayed finding must reject on resume.
    fs::write(
        &decision,
        draft
            .replace("/tools/packer", "/tools/other")
            .replace(" pending\n", " accept\n"),
    )
    .unwrap();
    let forged = pkg_cmd(&["update", "--resume"]);
    assert_ne!(forged.status.code(), Some(0));
    assert!(
        show(&forged).contains("findings changed"),
        "{}",
        show(&forged)
    );

    // Accept build phase, then target phase, then publish lock.
    fs::write(&decision, draft.replace(" pending\n", " accept\n")).unwrap();
    let product = pkg_cmd(&["update", "--resume"]);
    assert_eq!(product.status.code(), Some(3), "{}", show(&product));
    assert!(!lock.exists());
    let target_doc = app
        .join("build/package-manager")
        .join(format!("review-{target_name}.txt"));
    let graph = fs::read_to_string(&target_doc).unwrap();
    assert!(
        graph.contains("launched") && !graph.contains("launch_failed"),
        "{graph}"
    );
    fs::write(&target_doc, graph.replace(" pending\n", " accept\n")).unwrap();
    let published = pkg_cmd(&["update", "--resume"]);
    assert!(published.status.success(), "{}", show(&published));
    let locked = fs::read(&lock).unwrap();

    let audit = pkg_cmd(&["audit"]);
    assert!(audit.status.success(), "{}", show(&audit));
    assert_eq!(fs::read(&lock).unwrap(), locked);

    // Version 4 compilation route (`omega --check --allow ProgramLaunch --program ... build.omg`) consumes lock.
    let v4_compile = || {
        run_omega(
            &app,
            &[
                "--check",
                "--allow",
                "ProgramLaunch",
                "--program",
                "/tools/packer",
                tool_str,
                "build.omg",
            ],
        )
    };
    let unchanged = v4_compile();
    assert!(unchanged.status.success(), "{}", show(&unchanged));

    // Appending a byte to the executable changes its pinned sha256 -> v4 route refuses!
    {
        use std::io::Write;
        fs::OpenOptions::new()
            .append(true)
            .open(&tool)
            .unwrap()
            .write_all(&[0])
            .unwrap();
    }
    let changed = v4_compile();
    assert!(
        !changed.status.success(),
        "changed executable reused old acceptance"
    );
    assert_eq!(fs::read(&lock).unwrap(), locked);
}
