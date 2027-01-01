// End-to-end tests for Prism M2.1 runtime and stdlib services: `OsPageMemory` /
// `Run` extents, long/indexed command-line arguments, bulk stdio pipes, and
// scoped `WorkerPool` range dispatch across Psi and all six hosted targets.
#![cfg(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

#[path = "../../support/pool_package.rs"]
mod pool_package;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn library_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../source/library")
}

fn omega_executable() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_omega"))
}

fn host_target() -> &'static str {
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        "linux_x86_64"
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        "linux_arm64"
    } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        "macos_arm64"
    } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        "macos_x86_64"
    } else if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        "windows_x86_64"
    } else if cfg!(all(target_os = "windows", target_arch = "aarch64")) {
        "windows_arm64"
    } else {
        unreachable!("unsupported test host")
    }
}

fn all_targets() -> [&'static str; 6] {
    [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
        "windows_arm64",
    ]
}

fn show(output: &Output) -> String {
    format!(
        "status={:?}\nstdout_len={}\nstdout={:?}\nstderr={}",
        output.status.code(),
        output.stdout.len(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn build_target(project_directory: &Path, target: &str, output_directory: &Path) -> PathBuf {
    let report_path = output_directory.with_extension("report");
    let output = Command::new(omega_executable())
        .current_dir(project_directory)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .env_remove("OMEGA_HOST_PACKAGE_LOCK")
        .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
        .stdin(Stdio::null())
        .args([
            "build",
            "--target",
            target,
            "--build-dir",
            output_directory.to_str().unwrap(),
            "--report-file",
            report_path.to_str().unwrap(),
            "build.omg",
        ])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "build failed for target {target}:\n{}",
        show(&output)
    );
    let publication = std::fs::read_to_string(report_path).unwrap();
    let executable_path = PathBuf::from(
        publication
            .lines()
            .find_map(|line| line.strip_prefix("published native output to "))
            .expect("published executable"),
    );
    assert!(
        executable_path.is_file(),
        "missing native executable {}",
        executable_path.display()
    );
    executable_path
}

fn check_linux_desktop(executable: &Path, wayland: bool, x11: bool) {
    for (with_wayland, with_x11, expected) in [
        (false, false, 77),
        (true, false, if wayland { 0 } else { 77 }),
        (false, true, if x11 { 0 } else { 77 }),
    ] {
        if (with_wayland && std::env::var_os("OMEGA_TEST_WAYLAND").is_none())
            || (with_x11 && std::env::var_os("OMEGA_TEST_X11").is_none())
        {
            continue;
        }
        let mut command = Command::new("timeout");
        command
            .args(["-k", "2", "10"])
            .arg(executable)
            .stdin(Stdio::null());
        if !with_wayland {
            command.env("WAYLAND_DISPLAY", "/dev/null/omega-no-compositor");
        }
        if !with_x11 {
            command.env_remove("DISPLAY");
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.code(),
            Some(expected),
            "wayland={with_wayland} x11={with_x11}: {}",
            show(&output)
        );
    }
}

#[test]
fn portable_window_providers_build_and_honor_explicit_linux_selection() {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/linux_window/run/portable");
    let scratch = TemporaryDirectory::create("omega_window", false).unwrap();
    for target in all_targets() {
        let executable = build_target(&fixture, target, &scratch.path().join(target));
        if target == host_target() && target.starts_with("linux") {
            check_linux_desktop(&executable, true, true);
        }
    }

    // The client stays unchanged; only the application Build selects a backend.
    for (module, provider, wayland) in [
        ("wayland/wayland", "WaylandWindowHost", true),
        ("linux", "X11WindowHost", false),
    ] {
        let root = scratch.path().join(provider);
        fs::create_dir(&root).unwrap();
        fs::copy(fixture.join("main.omg"), root.join("main.omg")).unwrap();
        let build = fs::read_to_string(fixture.join("build.omg")).unwrap();
        let body = build.trim_end().strip_suffix('}').unwrap();
        let target = if host_target().starts_with("linux") {
            host_target()
        } else {
            "linux_x86_64"
        };
        fs::write(root.join("build.omg"),format!("use {{system}}/window/window.omg as api;\nuse {{system}}/window/platforms/linux/{module}.omg as provider;\n{body}\n    Build::select_provider::<|api|::WindowHost, |provider|::{provider}>(builder, {target});\n}}\n")).unwrap();
        let executable = build_target(&root, target, &root.join("output"));
        if target == host_target() {
            check_linux_desktop(&executable, wayland, !wayland);
        }
    }
}

#[test]
fn linux_x11_windows_build_for_both_hosts_and_expose_on_request() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/linux_window/run/x11");
    let scratch = TemporaryDirectory::create("omega_linux_x11", false).unwrap();
    for target in ["linux_x86_64", "linux_arm64"] {
        let executable = build_target(&fixture, target, &scratch.path().join(target));
        let image = fs::read(&executable).unwrap();
        assert!(
            image
                .windows(b"libX11.so.6\0".len())
                .any(|name| name == b"libX11.so.6\0")
        );
        // Opt in on a Linux desktop or Xvfb; ordinary builds need no X server or Xlib installation.
        if target == host_target() && std::env::var_os("OMEGA_TEST_X11").is_some() {
            let absent = Command::new(&executable)
                .env_remove("DISPLAY")
                .stdin(Stdio::null())
                .output()
                .unwrap();
            assert_eq!(absent.status.code(), Some(77), "{}", show(&absent));
            let visible = Command::new("timeout")
                .args(["-k", "2", "10"])
                .arg(executable)
                .stdin(Stdio::null())
                .output()
                .unwrap();
            assert!(visible.status.success(), "{}", show(&visible));
        }
    }
}

#[test]
fn posix_process_list_publishes_complete_utf8_rows() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/process_list/run/posix_snapshot");
    let scratch = TemporaryDirectory::create("omega_posix_process_list", false).unwrap();
    for target in ["linux_x86_64", "linux_arm64", "macos_x86_64", "macos_arm64"] {
        let executable = build_target(&fixture, target, &scratch.path().join(target));
        if target == host_target() {
            let output = Command::new(executable)
                .stdin(Stdio::null())
                .output()
                .unwrap();
            assert!(output.status.success(), "{}", show(&output));
        }
    }
}

#[test]
fn saved_run_field_survives_an_element_write_and_whole_owner_move() {
    let scratch = TemporaryDirectory::create("run-field", false).unwrap();
    let project = scratch.path();
    fs::write(project.join("build.omg"), r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as process;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "round_trip" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 2] = [
        Build::service::<|process|::StandardError>(builder),
        Build::service::<|vm|::OsPageMemory>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry_start);
}
"#).unwrap();
    fs::write(
        project.join("main.omg"),
        r#"use {system}/virtual_memory/pages.omg as pages;
use {system}/virtual_memory/virtual_memory.omg as vm;

use {omega}/language/core/authority/process_authority.omg as process;
use {system}/console/stderr.omg as err;

data Buffer [linear] {
    storage: |pages|::PageBuffer<u8>;
    count: u64;
}
data Result {
    case Present(buffer: Buffer);
    case Failed;
}
machine allocate() -> Result
    reaches |vm|::OsPageMemory
{
    let outcome: Result = match |pages|::allocate_bytes(4096u64) {
        |pages|::ZeroedAllocation::Ready { storage } -> {
            Result::Present { buffer: Buffer { storage: move storage, count: 4096u64 } }
        },
        |pages|::ZeroedAllocation::Failed -> (Result::Failed)
    };
    outcome
}
machine touch(bytes: @mutable [u8]) {
    match bytes.length > 0u64 {
        true -> { bytes[0u64] = 1u8; },
        _ -> {}
    };
}
machine release(buffer: Buffer)
    reaches |vm|::OsPageMemory
{
    |pages|::release_plain::<u8>(move buffer.storage);
}
machine transfer(dst: @mutable [u8], src: @Buffer) -> bool8 {
    let view: @[u8] = |pages|::as_slice(@src.storage);
    let outcome: bool8 = match view.length > 0u64 && dst.length > 0u64 {
        true -> { dst[0u64] = view[0u64]; (true) },
        _ -> (false)
    };
    outcome
}
machine grow(buffer: Buffer) -> bool8
    reaches |vm|::OsPageMemory
{
    let outcome: bool8 = match allocate() {
        Result::Present { buffer as replacement } -> {
            mutable larger: Buffer = move replacement;
            touch(|pages|::as_mut_slice(@mutable larger.storage));
            let copied: bool8 = transfer(|pages|::as_mut_slice(@mutable larger.storage), @buffer);
            release(move buffer);
            release(move larger);
            (copied)
        },
        Result::Failed -> { release(move buffer); (false) }
    };
    outcome
}
// The call may write external storage, but has no address into pending.
machine forwarded() -> Result
    reaches |vm|::OsPageMemory + |process|::StandardError
    terminates?
{
    let pending: Result = allocate();
    |err|::ErrorConsole::write("allocated");
    pending
}
machine entry_start()
    reaches |vm|::OsPageMemory + |process|::StandardError
    terminates?
{
    match forwarded() {
        Result::Present { buffer } -> { _ = grow(move buffer); },
        Result::Failed -> {}
    };
}
"#,
    )
    .unwrap();
    let saved = project.join("run-field.psi");
    let emit = || {
        Command::new(omega_executable())
            .current_dir(project)
            .env("OMEGA_LIBRARY_ROOT", library_root())
            .stdin(Stdio::null())
            .args(["build", "--target", host_target(), "--emit-psi"])
            .arg(&saved)
            .arg("build.omg")
            .output()
            .unwrap()
    };
    let emitted = emit();
    assert!(emitted.status.success(), "{}", show(&emitted));
    let inspect = || {
        Command::new(omega_executable())
            .args(["psi", "inspect", "--artifact"])
            .arg(&saved)
            .stdin(Stdio::null())
            .output()
            .unwrap()
    };
    let reopened = inspect();
    assert!(reopened.status.success(), "{}", show(&reopened));

    // Publication alone used to pass while the serial admission guard
    // treated all four interpreter-owned run operations as unbound.
    let execution = Command::new(omega_executable())
        .current_dir(project)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .stdin(Stdio::null())
        .args(["run", "--target", host_target(), "build.omg"])
        .output()
        .unwrap();
    assert!(execution.status.success(), "{}", show(&execution));

    let main_path = project.join("main.omg");
    let original = fs::read_to_string(&main_path).unwrap();
    let store = original.replace(
        "let copied:",
        "larger.count = 1u64;\n            let copied:",
    );
    assert_ne!(store, original);
    fs::write(&main_path, &store).unwrap();
    fs::remove_file(&saved).unwrap();
    let emitted = emit();
    assert!(emitted.status.success(), "{}", show(&emitted));
    let reopened = inspect();
    assert!(reopened.status.success(), "{}", show(&reopened));

    // A sibling store must not make the same allocation available
    // through both a mutable slice and a shared owner.
    fs::write(
        &main_path,
        store.replace("storage), @buffer);", "storage), @larger);"),
    )
    .unwrap();
    let conflict = Command::new(omega_executable())
        .current_dir(project)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .stdin(Stdio::null())
        .args(["--check", "--target", host_target(), "build.omg"])
        .output()
        .unwrap();
    assert!(
        !conflict.status.success()
            && String::from_utf8_lossy(&conflict.stderr).contains("conflicting loans"),
        "{}",
        show(&conflict)
    );

    // Truncating the final byte damages the appended Section 6 proof ledger commitment.
    let mut incomplete = fs::read(&saved).unwrap();
    incomplete.pop();
    fs::write(&saved, &incomplete).unwrap();
    let rejected = inspect();
    assert!(!rejected.status.success(), "{}", show(&rejected));
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("noncanonical Psi artifact sections"),
        "{}",
        show(&rejected)
    );

    // Truncating inside the framed artifact body fails closed with an unexpected-end error.
    incomplete.truncate(64);
    fs::write(&saved, &incomplete).unwrap();
    let truncated_body = inspect();
    assert!(
        !truncated_body.status.success(),
        "{}",
        show(&truncated_body)
    );
    assert!(
        String::from_utf8_lossy(&truncated_body.stderr).contains("unexpected end of Psi artifact"),
        "{}",
        show(&truncated_body)
    );
}

#[test]
fn vm_run_slice_retire_positive_and_negative_twins() {
    let scratch = TemporaryDirectory::create("omega_prism_vm_run", false).unwrap();
    let application_directory = scratch.path().join("pos");
    fs::create_dir(&application_directory).unwrap();
    fs::write(
        application_directory.join("main.omg"),
        r#"use {omega}/language/core/authority/process_authority.omg as process;
use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {system}/console/console.omg;
use {system}/virtual_memory/pages.omg as pages;
use {system}/virtual_memory/virtual_memory.omg as vm;

// Marker for wrapped test transformation below.

machine check_zeroed(bytes: @[u8], i: u64, n: u64) -> bool8
requires n <= bytes.length, i <= n
terminates by n - i
reaches none {
    transition i < n {
        true -> step(bytes, i, n),
        false -> true
    }
    machine step(bytes: @[u8], i: u64, n: u64) -> bool8
    requires n <= bytes.length, i < n
    terminates by n - i
    reaches none {
        transition bytes[i] == 0u8 {
            true -> check_zeroed(bytes, i + 1u64, n),
            false -> false
        }
    }
}

machine fill_pattern(bytes: @mutable [u8], i: u64, n: u64)
requires n <= bytes.length, i <= n
terminates by n - i
reaches none {
    transition i < n {
        true -> write_one(bytes, i, n),
        false -> done()
    }
    machine write_one(bytes: @mutable [u8], i: u64, n: u64)
    requires n <= bytes.length, i < n
    terminates by n - i
    reaches none {
        bytes[i] = ((i *% 17u64 +% 3u64) & 255u64) as u8;
        fill_pattern(bytes, i + 1u64, n);
    }
    machine done() reaches none {}
}

machine verify_pattern(bytes: @[u8], i: u64, n: u64) -> bool8
requires n <= bytes.length, i <= n
terminates by n - i
reaches none {
    transition i < n {
        true -> check_one(bytes, i, n),
        false -> true
    }
    machine check_one(bytes: @[u8], i: u64, n: u64) -> bool8
    requires n <= bytes.length, i < n
    terminates by n - i
    reaches none {
        let want: u8 = ((i *% 17u64 +% 3u64) & 255u64) as u8;
        transition bytes[i] == want {
            true -> verify_pattern(bytes, i + 1u64, n),
            false -> false
        }
    }
}

machine fail() reaches none crashes? Trap {
    crash Trap;
}

public machine main()
reaches |vm|::OsPageMemory, |process|::StandardOutput
crashes? Trap {
    match |vm|::VirtualMemoryHost::try_allocate(18446744073709551615u64) {
        |vm|::VirtualMemoryResult::Ok { mapping } -> drop_unexpected_ok(move mapping),
        |vm|::VirtualMemoryResult::Failed { code } -> drop_failed(code)
    };

    machine drop_failed(_code: i32)
    reaches |vm|::OsPageMemory, |process|::StandardOutput
    crashes? Trap {
        alloc_real(true);
    }

    machine drop_unexpected_ok(
        storage: |backing|::AcquiredRegion<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ZeroFilled, |vm|::OsPageTicket>
    )
    reaches |vm|::OsPageMemory, |process|::StandardOutput
    crashes? Trap {
        |vm|::deallocate_zeroed(move storage);
        alloc_real(false);
    }

    machine alloc_real(zero_refused: bool8)
    reaches |vm|::OsPageMemory, |process|::StandardOutput
    crashes? Trap {
        match |pages|::allocate_bytes(8192u64) {
            |pages|::ZeroedAllocation::Ready { storage } -> run_with_storage(move storage, zero_refused),
            |pages|::ZeroedAllocation::Failed -> fail()
        };
    }

    machine run_with_storage(
        storage: |pages|::PageBuffer<u8>,
        zero_refused: bool8
    )
    reaches |vm|::OsPageMemory, |process|::StandardOutput
    crashes? Trap {
        transition storage.byte_length >= 8192u64 {
            true -> exercise(move storage, zero_refused),
            false -> drop_and_fail(move storage)
        }
    }

    machine drop_and_fail(storage: |pages|::PageBuffer<u8>)
    reaches |vm|::OsPageMemory crashes? Trap {
        |pages|::release_plain::<u8>(move storage);
        fail();
    }

    machine exercise(
        storage: |pages|::PageBuffer<u8>,
        zero_refused: bool8
    )
    reaches |vm|::OsPageMemory, |process|::StandardOutput
    crashes? Trap {
        mutable byte_run: |pages|::PageBuffer<u8> = move storage;
        let orig_len: u64 = byte_run.count;
        let ro_init: @[u8] = |pages|::as_slice(@byte_run);
        let len_ok: bool8 = ro_init.length == byte_run.count && orig_len == byte_run.byte_length;
        let zero_ok: bool8 = check_zeroed(ro_init, 0u64, orig_len);
        let rw: @mutable [u8] = |pages|::as_mut_slice(@mutable byte_run);
        fill_pattern(rw, 0u64, orig_len);
        let ro_after: @[u8] = |pages|::as_slice(@byte_run);
        let first_ok: bool8 = ro_after.length > 0u64 && ro_after[0u64] == 3u8;
        let pat_ok: bool8 = verify_pattern(ro_after, 0u64, orig_len);

        let retired: |backing|::AcquiredRegion<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, |vm|::OsPageTicket> =
            |pages|::into_backing_plain::<u8>(move byte_run);
        let retire_ok: bool8 = retired.length == orig_len;
        |vm|::VirtualMemoryHost::deallocate(move retired);

        transition zero_refused && len_ok && zero_ok && first_ok && pat_ok && retire_ok {
            true -> ok(),
            false -> fail()
        }
    }

    machine ok() reaches |process|::StandardOutput {
        |console|::Console::write_line("VM_RUN_OK");
    }
}
"#,
    )
    .unwrap();
    fs::write(
        application_directory.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as process;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "vm_run_pos" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 2] = [
        Build::service::<|vm|::OsPageMemory>(plan),
        Build::service::<|process|::StandardOutput>(plan)
    ];
    _ = |dependency|::add(plan, system, @reach[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();

    for target in all_targets() {
        let output_directory = scratch.path().join(format!("out_{target}"));
        let executable_path = build_target(&application_directory, target, &output_directory);
        if target == host_target() {
            let native = Command::new(&executable_path)
                .stdin(Stdio::null())
                .output()
                .unwrap();
            assert!(native.status.success(), "native failed: {}", show(&native));
            assert_eq!(native.stdout, b"VM_RUN_OK\n");

            let psi = Command::new(omega_executable())
                .current_dir(&application_directory)
                .env("OMEGA_LIBRARY_ROOT", library_root())
                .stdin(Stdio::null())
                .args(["run", "--target", target, "build.omg"])
                .output()
                .unwrap();
            assert!(psi.status.success(), "Psi failed: {}", show(&psi));
            assert_eq!(psi.stdout, native.stdout);

            let saved = scratch.path().join("vm-run.psi");
            let emitted = Command::new(omega_executable())
                .current_dir(&application_directory)
                .env("OMEGA_LIBRARY_ROOT", library_root())
                .stdin(Stdio::null())
                .args(["build", "--target", target, "--emit-psi"])
                .arg(&saved)
                .arg("build.omg")
                .output()
                .unwrap();
            assert!(emitted.status.success(), "{}", show(&emitted));

            let reopened = Command::new(omega_executable())
                .args(["psi", "inspect", "--artifact"])
                .arg(saved)
                .stdin(Stdio::null())
                .output()
                .unwrap();
            assert!(reopened.status.success(), "{}", show(&reopened));
        }
    }

    // The call result has an owned PageBuffer and a borrowed byte field.
    // Reading the PageBuffer directly needs its projected origin. Releasing
    // the borrowed sibling must leave the custody claim intact for retire.
    let main_path = application_directory.join("main.omg");
    let wrapped = fs::read_to_string(&main_path)
        .unwrap()
        .replace(
            "// Marker for wrapped test transformation below.",
            r#"public data Wrapped<'a> [linear] {
    tag: @'a [u8];
    payload: |pages|::PageBuffer<u8>;
}

machine wrap<'a>(
    tag: @'a [u8],
    payload: |pages|::PageBuffer<u8>
) -> Wrapped<'a> reaches none {
    Wrapped { tag: tag, payload: move payload }
}"#,
        )
        .replace(
            "let ro_after: @[u8] = |pages|::as_slice(@byte_run);",
            r#"let marker: [u8; 2] = [17u8, 18u8];
        let wrapped: Wrapped = wrap(@marker[..], move byte_run);
        let ro_after: @[u8] = |pages|::as_slice(@wrapped.payload);"#,
        )
        .replace(
            "verify_pattern(ro_after, 0u64, orig_len)",
            "ro_after.length == orig_len && verify_pattern(ro_after, 0u64, ro_after.length)",
        )
        .replace(
            "into_backing_plain::<u8>(move byte_run)",
            "into_backing_plain::<u8>(move wrapped.payload)",
        );
    assert!(wrapped.contains("as_slice(@wrapped.payload)"));
    fs::write(main_path, wrapped).unwrap();
    let psi = Command::new(omega_executable())
        .current_dir(&application_directory)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .stdin(Stdio::null())
        .args(["run", "--target", host_target(), "build.omg"])
        .output()
        .unwrap();
    assert!(psi.status.success(), "{}", show(&psi));
    assert_eq!(psi.stdout, b"VM_RUN_OK\n");
    let executable_path = build_target(
        &application_directory,
        host_target(),
        &scratch.path().join("wrapped"),
    );
    let native = Command::new(&executable_path)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(native.status.success(), "{}", show(&native));
    assert_eq!(native.stdout, b"VM_RUN_OK\n");
    assert_eq!(psi.stderr, native.stderr);

    // Negative twin 1: non-u8 element type rejected for allocate_bytes.
    let negative_non_u8 = scratch.path().join("neg_non_u8");
    fs::create_dir(&negative_non_u8).unwrap();
    fs::write(
        negative_non_u8.join("main.omg"),
        r#"use {system}/virtual_memory/pages.omg as pages;
use {system}/virtual_memory/virtual_memory.omg as vm;

public machine main() reaches |vm|::OsPageMemory crashes? Trap {
    match |pages|::allocate_bytes(4096u64) {
        |pages|::ZeroedAllocation::Ready { storage } -> {
            let r: |pages|::PageBuffer<u32> = move storage;
            let _s: @[u32] = |pages|::as_slice(@r);
            |pages|::release_plain::<u32>(move r);
        },
        |pages|::ZeroedAllocation::Failed -> {}
    };
}
"#,
    )
    .unwrap();
    fs::write(
        negative_non_u8.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/virtual_memory/virtual_memory.omg as vm;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "neg_non_u8" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 1] = [Build::service::<|vm|::OsPageMemory>(plan)];
    _ = |dependency|::add(plan, system, @reach[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
    let neg1 = Command::new(omega_executable())
        .current_dir(&negative_non_u8)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .stdin(Stdio::null())
        .args(["--check", "--target", host_target(), "build.omg"])
        .output()
        .unwrap();
    assert!(
        !neg1.status.success(),
        "non-u8 allocate_bytes must be refused"
    );

    // Negative twin 2: dropping / not deallocating retired AcquiredRegion must be refused cleanly.
    let negative_leak = scratch.path().join("neg_leak");
    fs::create_dir(&negative_leak).unwrap();
    fs::write(
        negative_leak.join("main.omg"),
        r#"use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {system}/virtual_memory/pages.omg as pages;
use {system}/virtual_memory/virtual_memory.omg as vm;

public machine main() reaches |vm|::OsPageMemory crashes? Trap {
    match |pages|::allocate_bytes(4096u64) {
        |pages|::ZeroedAllocation::Ready { storage } -> {
            let _leaked: |backing|::AcquiredRegion<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, |vm|::OsPageTicket> =
                |pages|::into_backing_plain::<u8>(move storage);
        },
        |pages|::ZeroedAllocation::Failed -> {}
    };
}
"#,
    )
    .unwrap();
    fs::write(
        negative_leak.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/virtual_memory/virtual_memory.omg as vm;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "neg_leak" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 1] = [Build::service::<|vm|::OsPageMemory>(plan)];
    _ = |dependency|::add(plan, system, @reach[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
    let neg2 = Command::new(omega_executable())
        .current_dir(&negative_leak)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .stdin(Stdio::null())
        .args(["--check", "--target", host_target(), "build.omg"])
        .output()
        .unwrap();
    assert!(
        !neg2.status.success(),
        "discarding linear retired AcquiredRegion must be refused"
    );

    // Negative twin 3: writing through shared @[u8] from pages::as_slice must be refused.
    let negative_read_only_write = scratch.path().join("neg_ro_write");
    fs::create_dir(&negative_read_only_write).unwrap();
    fs::write(
        negative_read_only_write.join("main.omg"),
        r#"use {system}/virtual_memory/pages.omg as pages;
use {system}/virtual_memory/virtual_memory.omg as vm;

public machine main() reaches |vm|::OsPageMemory crashes? Trap {
    match |pages|::allocate_bytes(4096u64) {
        |pages|::ZeroedAllocation::Ready { storage } -> {
            let ro: @[u8] = |pages|::as_slice(@storage);
            ro[0] = 7u8;
            |pages|::release_plain::<u8>(move storage);
        },
        |pages|::ZeroedAllocation::Failed -> {}
    };
}
"#,
    )
    .unwrap();
    fs::write(
        negative_read_only_write.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/virtual_memory/virtual_memory.omg as vm;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "neg_ro_write" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 1] = [Build::service::<|vm|::OsPageMemory>(plan)];
    _ = |dependency|::add(plan, system, @reach[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
    let neg3 = Command::new(omega_executable())
        .current_dir(&negative_read_only_write)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .stdin(Stdio::null())
        .args(["--check", "--target", host_target(), "build.omg"])
        .output()
        .unwrap();
    assert!(
        !neg3.status.success(),
        "writing through shared pages::as_slice must be refused"
    );
}

#[test]
fn command_line_slice_supports_long_and_bounded_args_across_all_targets() {
    let scratch = TemporaryDirectory::create("omega_prism_cmdline_slice", false).unwrap();
    let application_directory = scratch.path().join("app");
    fs::create_dir(&application_directory).unwrap();
    fs::write(
        application_directory.join("main.omg"),
        r#"use {system}/arguments/arguments.omg;
use {system}/console/console.omg;
use {system}/filesystem/filesystem.omg;
use {omega}/language/core/authority/process_authority.omg as process;

public machine main()
reaches |process|::ProcessArguments, |process|::StandardOutput
terminates? {
    mutable fixed: [u8; 4096];
    let fixed_len: u64 = |arguments|::CommandLine::read_command_line_slice(@mutable fixed[..]);
    mutable wide: [u8; 8192];
    let wide_len: u64 = |arguments|::CommandLine::read_command_line_slice(@mutable wide[..]);
    mutable tiny: [u8; 8];
    let tiny_len: u64 = |arguments|::CommandLine::read_command_line_slice(@mutable tiny[..]);

    transition fixed_len <= 4096u64 && wide_len > 4096u64 && wide_len <= 8192u64 && tiny_len == 8u64 {
        true -> ok(wide, wide_len),
        false -> bad()
    }

    machine ok(wide: [u8; 8192], wide_len: u64)
    requires wide_len <= 8192u64
    reaches |process|::StandardOutput
    terminates? {
        let _r: |filesystem|::IoResult = |console|::Console::write_stdout_bytes(@wide[0..wide_len]);
    }

    machine bad() reaches |process|::StandardOutput {
        |console|::Console::write_line("CMD_BAD");
    }
}
"#,
    )
    .unwrap();
    fs::write(
        application_directory.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as process;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "cmdline_slice_test" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 2] = [
        Build::service::<|process|::ProcessArguments>(plan),
        Build::service::<|process|::StandardOutput>(plan)
    ];
    _ = |dependency|::add(plan, system, @reach[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();

    let long_payload = "A".repeat(5200);
    for target in all_targets() {
        let output_directory = scratch.path().join(format!("out_{target}"));
        let executable_path = build_target(&application_directory, target, &output_directory);
        if target == host_target() {
            let native = Command::new(&executable_path)
                .stdin(Stdio::null())
                .args(["--flag", &long_payload, "--tail"])
                .output()
                .unwrap();
            assert!(native.status.success(), "native failed: {}", show(&native));
            let stdout_text = String::from_utf8_lossy(&native.stdout);
            assert!(
                stdout_text.contains(&long_payload) && stdout_text.ends_with("--tail\0")
                    || stdout_text.contains("--tail"),
                "missing long payload in native stdout (len={})",
                native.stdout.len()
            );

            let psi = Command::new(omega_executable())
                .current_dir(&application_directory)
                .env("OMEGA_LIBRARY_ROOT", library_root())
                .stdin(Stdio::null())
                .args([
                    "run",
                    "--target",
                    target,
                    "build.omg",
                    "--",
                    "--flag",
                    &long_payload,
                    "--tail",
                ])
                .output()
                .unwrap();
            assert!(psi.status.success(), "Psi failed: {}", show(&psi));
            let psi_text = String::from_utf8_lossy(&psi.stdout);
            assert!(
                psi_text.contains(&long_payload) && psi_text.contains("--tail"),
                "missing long payload in Psi stdout (len={})",
                psi.stdout.len()
            );
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn linux_cli_entry_receives_kernel_argument_bytes() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::process::CommandExt;

    let scratch = TemporaryDirectory::create("omega_linux_cli_entry", false).unwrap();
    let project =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/arguments/run/linux_cli_entry");
    let executable = build_target(&project, host_target(), scratch.path());
    let output = Command::new(&executable)
        .arg0("custom zero")
        .arg("two words")
        .arg(OsStr::from_bytes(&[0xff]))
        .arg("")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "Linux CLI entry: {}",
        show(&output)
    );
    let build_launcher = project
        .with_file_name("launcher_round_trip")
        .join("build_launcher");
    let tools_directory = scratch.path().join("tools");
    fs::create_dir(&tools_directory).unwrap();
    let reader_name = if cfg!(windows) {
        "reader.exe"
    } else {
        "reader"
    };
    fs::copy(&executable, tools_directory.join(reader_name)).unwrap();
    let directory_map = format!("{}::/tools", tools_directory.display());
    let output = Command::new(omega_executable())
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .current_dir(build_launcher)
        .args([
            "build",
            "--allow",
            "ProgramLaunch",
            "--build-directories-readonly",
            &directory_map,
        ])
        .arg("--build-dir")
        .arg(scratch.path().join("launch"))
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "Build launch without procfs: {}",
        show(&output)
    );
}

#[test]
fn windows_indexed_arguments_preserve_boundaries_and_utf16_errors() {
    let scratch = TemporaryDirectory::create("omega_indexed_arguments", false).unwrap();
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/arguments/run");
    let raw = fixtures.join("windows_wide_units");
    let native = build_target(&raw, host_target(), &scratch.path().join("raw"));
    let output = Command::new(native).output().unwrap();
    assert!(
        output.status.success(),
        "wide-unit controls native: {}",
        show(&output)
    );
    let raw_psi = Command::new(omega_executable())
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .current_dir(&raw)
        .args(["run", "--target", host_target(), "build.omg"])
        .output()
        .unwrap();
    assert!(
        raw_psi.status.success(),
        "wide-unit controls Psi: {}",
        show(&raw_psi)
    );

    let product = fixtures.join("windows_indexed");
    let arguments = ["notes draft", "", "a\"b", "trail \\", "é😀"];
    for target in ["windows_x86_64", "windows_arm64"] {
        let native = build_target(&product, target, &scratch.path().join(target));
        let psi = Command::new(omega_executable())
            .env("OMEGA_LIBRARY_ROOT", library_root())
            .current_dir(&product)
            .args(["run", "--target", target, "build.omg", "--"])
            .args(arguments)
            .output()
            .unwrap();
        assert!(psi.status.success(), "{target} Psi: {}", show(&psi));
        if target == host_target() {
            let output = Command::new(&native).args(arguments).output().unwrap();
            assert!(
                output.status.success(),
                "{target} native: {}",
                show(&output)
            );
            // Exercise Windows's quoted program-name rule through GetCommandLineW
            // by launching the native PE from a directory whose path contains a space.
            let spaced_directory = scratch.path().join("program space");
            fs::create_dir(&spaced_directory).unwrap();
            let spaced_executable = spaced_directory.join("omega-program.exe");
            fs::copy(&native, &spaced_executable).unwrap();
            let spaced = Command::new(&spaced_executable)
                .args(arguments)
                .output()
                .unwrap();
            assert!(
                spaced.status.success(),
                "{target} native (spaced program path): {}",
                show(&spaced)
            );
        }
    }
}

#[cfg(windows)]
#[test]
fn windows_environment_preserves_utf8_sizes_and_distinguishes_empty_values() {
    let scratch = TemporaryDirectory::create("omega_windows_environment", false).unwrap();
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/arguments/run/windows_environment");
    for target in ["windows_x86_64", "windows_arm64"] {
        let executable = build_target(&fixture, target, &scratch.path().join(target));
        if target == host_target() {
            let output = Command::new(executable)
                .env_clear()
                .env("OMEGA_EMPTY", "")
                .env(
                    "OMEGA_TEST_A_NAME_LONGER_THAN_THIRTY_ONE_BYTES_é😀",
                    format!("{}é😀", "a".repeat(4096)),
                )
                .output()
                .unwrap();
            assert!(
                output.status.success(),
                "Windows environment: {}",
                show(&output)
            );
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn linux_environment_reads_exact_names_and_executable_path() {
    let scratch = TemporaryDirectory::create("omega_linux_environment", false).unwrap();
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/arguments/run/linux_environment");
    let executable = build_target(&fixture, host_target(), scratch.path());
    let output = Command::new(executable)
        .env_clear()
        .env("OMEGA_TEST_EMPTY", "")
        // Start OMEGA_TEST_VALUE at byte 1015, crossing a 1024-byte read.
        .env("OMEGA_TEST_PAD", "x".repeat(981))
        .env("OMEGA_TEST_VALUE", format!("{}=z", "a".repeat(1024)))
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "Linux environment: {}",
        show(&output)
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn posix_indexed_arguments_preserve_original_bytes_across_reads() {
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;

    let scratch = TemporaryDirectory::create("omega_posix_arguments", false).unwrap();
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/arguments/run/posix_bytes_and_chunks");
    let executable = build_target(&fixture, host_target(), scratch.path());
    let output = Command::new(executable)
        .arg(format!("{} z", "a".repeat(1024)))
        .arg(OsString::from_vec(vec![0xff, 0xfe]))
        .arg("")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "native POSIX argv: {}",
        show(&output)
    );
}

fn indexed_posix_product(root: &Path) -> PathBuf {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/arguments/run");
    let product = root.join("product");
    fs::create_dir(&product).unwrap();
    fs::copy(
        fixtures.join("windows_indexed/main.omg"),
        product.join("main.omg"),
    )
    .unwrap();
    fs::copy(
        fixtures.join("posix_bytes_and_chunks/build.omg"),
        product.join("build.omg"),
    )
    .unwrap();
    product
}

#[test]
fn linux_x64_psi_reads_indexed_arguments_from_the_installed_provider() {
    let scratch = TemporaryDirectory::create("omega_linux_indexed_arguments", false).unwrap();
    let product = indexed_posix_product(scratch.path());
    let psi = Command::new(omega_executable())
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .current_dir(&product)
        .args(["run", "--target", "linux_x86_64", "build.omg", "--"])
        .args(["notes draft", "", "a\"b", "trail \\", "é😀"])
        .output()
        .unwrap();
    assert!(
        psi.status.success(),
        "Linux argument provider: {}",
        show(&psi)
    );
}

#[test]
fn macos_indexed_arguments_agree_between_psi_and_native() {
    let scratch = TemporaryDirectory::create("omega_macos_indexed_arguments", false).unwrap();
    let product = indexed_posix_product(scratch.path());
    let arguments = ["notes draft", "", "a\"b", "trail \\", "é😀"];
    for target in ["macos_arm64", "macos_x86_64"] {
        let native = build_target(&product, target, &scratch.path().join(target));
        let psi = Command::new(omega_executable())
            .env("OMEGA_LIBRARY_ROOT", library_root())
            .current_dir(&product)
            .args(["run", "--target", target, "build.omg", "--"])
            .args(arguments)
            .output()
            .unwrap();
        assert!(psi.status.success(), "{target} Psi: {}", show(&psi));
        if target == host_target() {
            let output = Command::new(native).args(arguments).output().unwrap();
            assert!(
                output.status.success(),
                "{target} native: {}",
                show(&output)
            );
        }
    }
}

#[test]
fn bulk_stdio_pipes_round_trip_large_payloads_native_and_psi() {
    let scratch = TemporaryDirectory::create("omega_prism_bulk_stdio", false).unwrap();
    let application_directory = scratch.path().join("app");
    fs::create_dir(&application_directory).unwrap();
    fs::write(
        application_directory.join("main.omg"),
        r#"use {system}/console/console.omg;
use {system}/console/stderr.omg;
use {system}/filesystem/filesystem.omg;
use {omega}/language/core/authority/process_authority.omg as process;

machine pump_stdin()
reaches |process|::StandardInput, |process|::StandardOutput, |process|::StandardError
blocks? terminates? {
    mutable buf: [u8; 4096];
    let rd: |filesystem|::IoResult = blocks? |console|::Console::read_stdin_bytes(@mutable buf[..]);
    transition rd {
        |filesystem|::IoResult::Ok { count } -> blocks? handle_read(buf, count),
        _ -> report_err()
    }

    machine handle_read(buf: [u8; 4096], count: u64)
    reaches |process|::StandardInput, |process|::StandardOutput, |process|::StandardError
    blocks? terminates? {
        transition count > 0u64 && count <= 4096u64 {
            true -> blocks? write_chunk(buf, count),
            false -> finish()
        }
    }

    machine write_chunk(buf: [u8; 4096], n: u64)
    requires n > 0u64, n <= 4096u64
    reaches |process|::StandardInput, |process|::StandardOutput, |process|::StandardError
    blocks? terminates? {
        let wr: |filesystem|::IoResult = |console|::Console::write_stdout_bytes(@buf[0..n]);
        transition wr {
            |filesystem|::IoResult::Ok { count } -> blocks? drop_count_and_pump(count),
            _ -> report_err()
        }
    }

    machine drop_count_and_pump(_count: u64)
    reaches |process|::StandardInput, |process|::StandardOutput, |process|::StandardError
    blocks? terminates? {
        blocks? pump_stdin();
    }

    machine finish() reaches |process|::StandardError terminates? {
        let _err: |filesystem|::IoResult = |stderr|::ErrorConsole::write_stderr_bytes("STDERR_OK");
    }

    machine report_err() reaches |process|::StandardError terminates? {
        let _err: |filesystem|::IoResult = |stderr|::ErrorConsole::write_stderr_bytes("IO_ERR");
    }
}

public machine main()
reaches |process|::StandardInput, |process|::StandardOutput, |process|::StandardError
blocks? terminates? {
    blocks? pump_stdin();
}
"#,
    )
    .unwrap();
    fs::write(
        application_directory.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as process;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "bulk_stdio_test" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 3] = [
        Build::service::<|process|::StandardInput>(plan),
        Build::service::<|process|::StandardOutput>(plan),
        Build::service::<|process|::StandardError>(plan)
    ];
    _ = |dependency|::add(plan, system, @reach[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();

    // 20,000-byte binary payload spanning multiple 4 KiB read chunks + embedded NUL/CR/LF.
    let mut payload = Vec::with_capacity(20_000);
    for byte_index in 0..20_000usize {
        payload.push(((byte_index * 73 + 11) % 256) as u8);
    }

    for target in all_targets() {
        let output_directory = scratch.path().join(format!("out_{target}"));
        let executable_path = build_target(&application_directory, target, &output_directory);
        if target == host_target() {
            let mut child = Command::new(&executable_path)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child.stdin.take().unwrap().write_all(&payload).unwrap();
            let native = child.wait_with_output().unwrap();
            assert!(native.status.success(), "native failed: {}", show(&native));
            assert_eq!(native.stdout, payload);
            assert_eq!(native.stderr, b"STDERR_OK");

            let mut psi_child = Command::new(omega_executable())
                .current_dir(&application_directory)
                .env("OMEGA_LIBRARY_ROOT", library_root())
                .args(["run", "--target", target, "build.omg"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            psi_child.stdin.take().unwrap().write_all(&payload).unwrap();
            let psi = psi_child.wait_with_output().unwrap();
            assert!(psi.status.success(), "Psi failed: {}", show(&psi));
            assert_eq!(psi.stdout, native.stdout);
            assert_eq!(psi.stderr, native.stderr);
        }
    }
}

#[test]
fn worker_pool_scoped_parallel_for_ranges_threads_1_and_4() {
    let scratch = TemporaryDirectory::create("omega_prism_worker_pool_ranges", false).unwrap();
    pool_package::stage(scratch.path(), "worker-pool");
    let application_directory = scratch.path().join("app");
    fs::create_dir(&application_directory).unwrap();
    fs::write(
        application_directory.join("main.omg"),
        r#"use {worker_pool}/worker_pool.omg as pool;
use {worker_pool}/worker_pool_state.omg as pool_state;
use {system}/console/console.omg;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
use {omega}/language/core/authority/process_authority.omg as process;

machine sum_range_task(cur: u64, end: u64, bias: u64, acc: u64) -> u64
requires cur <= end
terminates by end - cur
reaches none {
    transition cur < end {
        true -> sum_range_task((cur + 1u64), end, bias, ((acc +% cur) +% bias)),
        false -> acc
    }
}

public RangeSumTask satisfies |pool_state|::WorkerTask {
    machine run(pool: @|pool_state|::WorkerPoolState, worker_id: u64, ticket: u64, task_arg: u64)
    reaches none
    terminates? {
        let r: |pool_state|::WorkerRange = |pool_state|::range_for_ticket(pool, ticket);
        let acc: u64 = sum_range_task(r.start, r.end, task_arg, 0u64);
        let _prev: u64 = pool.shared_accumulator.fetch_add(acc, ReceivePublish);
        let _w: u64 = worker_id;
    }
}

machine fail() reaches none crashes? Trap {
    crash Trap;
}

public machine main()
reaches |core_wait|::WaitWake, |process|::StandardOutput
blocks?
terminates?
crashes? Trap crashes? Abort {
    // 1. Test `--threads 1` inline path via reusable WorkerPoolState (zero spawn).
    mutable state: |pool_state|::WorkerPoolState;
    |pool|::initialize(@mutable state);
    |pool|::store_slot_arg(@state, 0u64, 2u64, 99u64);
    let slot_ok: bool8 = |pool|::load_slot_arg(@state, 0u64, 2u64) == 99u64;

    let job1: |pool_state|::SharedBufferJob = |pool_state|::SharedBufferJob {
        worker_count: 1u64,
        total_items: 100u64,
        chunk_size: 16u64,
        task_arg: 1u64
    };
    |pool|::parallel_for_ranges_inline(@state, job1);
    // Sum of (i + 1) for i in 0..100 = 100 * 101 / 2 = 5050.
    let inline_ok: bool8 = state.shared_accumulator.load(Receive) == 5050u64;

    // 2. Test static equal worker partitioning (`partition_for_worker`).
    let p0: |pool_state|::WorkerRange = |pool_state|::partition_for_worker(10u64, 4u64, 0u64);
    let p1: |pool_state|::WorkerRange = |pool_state|::partition_for_worker(10u64, 4u64, 1u64);
    let p2: |pool_state|::WorkerRange = |pool_state|::partition_for_worker(10u64, 4u64, 2u64);
    let p3: |pool_state|::WorkerRange = |pool_state|::partition_for_worker(10u64, 4u64, 3u64);
    let part_ok: bool8 = p0.start == 0u64 && p0.end == 3u64
        && p1.start == 3u64 && p1.end == 6u64
        && p2.start == 6u64 && p2.end == 8u64
        && p3.start == 8u64 && p3.end == 10u64;

    // 3. Test scoped 4-thread parallel range dispatch.
    mutable state4: |pool_state|::WorkerPoolState;
    |pool|::initialize(@mutable state4);
    let handles: |pool_state|::WorkerPoolHandles = blocks? |pool|::start_tasks(@state4, 4u64);
    let job4: |pool_state|::SharedBufferJob = |pool_state|::SharedBufferJob {
        worker_count: handles.worker_count,
        total_items: 1000u64,
        chunk_size: 32u64,
        task_arg: 0u64
    };
    blocks? |pool|::parallel_for_ranges(@state4, job4);
    let sum4: u64 = state4.shared_accumulator.load(Receive);
    blocks? |pool|::shutdown_and_join(@state4, move handles);
    // Sum of 0..1000 = 999 * 1000 / 2 = 499500.
    let multi_ok: bool8 = sum4 == 499500u64;

    // Verify `scoped_parallel_for_ranges` handles both `--threads 1` and `--threads 4`.
    blocks? |pool|::scoped_parallel_for_ranges(1u64, 64u64, 16u64, 0u64);
    blocks? |pool|::scoped_parallel_for_ranges(4u64, 64u64, 16u64, 0u64);

    transition slot_ok && inline_ok && part_ok && multi_ok {
        true -> ok(),
        false -> fail()
    }

    machine ok() reaches |process|::StandardOutput {
        |console|::Console::write_line("POOL_OK");
    }
}
"#,
    )
    .unwrap();
    fs::write(
        application_directory.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
use {omega}/language/core/authority/process_authority.omg as process;
use {worker_pool}/worker_pool_state.omg as pool_state;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "worker_pool_ranges_test" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 2] = [
        Build::service::<|core_wait|::WaitWake>(plan),
        Build::service::<|process|::StandardOutput>(plan)
    ];
    _ = |dependency|::add(plan, system, @reach[..]);
    let workers: DependencyDescription = |dependency|::from_source(Source::Path { location: "../worker-pool" });
    _ = |dependency|::add(plan, workers, @reach[0..1]);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::RangeSumTask>(plan, linux_x86_64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::RangeSumTask>(plan, linux_arm64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::RangeSumTask>(plan, macos_arm64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::RangeSumTask>(plan, macos_x86_64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::RangeSumTask>(plan, windows_x86_64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::RangeSumTask>(plan, windows_arm64);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();

    for target in all_targets() {
        let output_directory = scratch.path().join(format!("out_{target}"));
        let executable_path = build_target(&application_directory, target, &output_directory);
        if target == host_target() {
            let native = Command::new(&executable_path)
                .stdin(Stdio::null())
                .output()
                .unwrap();
            assert!(native.status.success(), "native failed: {}", show(&native));
            assert_eq!(native.stdout, b"POOL_OK\n");
        }
    }

    // Verify `--threads 1` inline scoped_parallel_for_ranges runs identically on native and Psi.
    let inline_directory = scratch.path().join("inline_psi");
    fs::create_dir(&inline_directory).unwrap();
    fs::write(
        inline_directory.join("main.omg"),
        r#"use {worker_pool}/worker_pool.omg as pool;
use {worker_pool}/worker_pool_state.omg as pool_state;
use {system}/console/console.omg;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
use {omega}/language/core/authority/process_authority.omg as process;

machine sum_range_inline(cur: u64, end: u64, bias: u64, acc: u64) -> u64
requires cur <= end
terminates by end - cur
reaches none {
    transition cur < end {
        true -> sum_range_inline((cur + 1u64), end, bias, ((acc +% cur) +% bias)),
        false -> acc
    }
}

public InlineRangeTask satisfies |pool_state|::WorkerTask {
    machine run(pool: @|pool_state|::WorkerPoolState, worker_id: u64, ticket: u64, task_arg: u64)
    reaches none
    terminates? {
        let r: |pool_state|::WorkerRange = |pool_state|::range_for_ticket(pool, ticket);
        let acc: u64 = sum_range_inline(r.start, r.end, task_arg, 0u64);
        let _prev: u64 = pool.shared_accumulator.fetch_add(acc, ReceivePublish);
        let _w: u64 = worker_id;
    }
}

public machine main()
reaches |process|::StandardOutput
terminates? {
    mutable state: |pool_state|::WorkerPoolState;
    |pool|::initialize(@mutable state);
    let job: |pool_state|::SharedBufferJob = |pool_state|::SharedBufferJob {
        worker_count: 1u64,
        total_items: 50u64,
        chunk_size: 7u64,
        task_arg: 2u64
    };
    |pool|::parallel_for_ranges_inline(@state, job);
    // Sum of (i + 2) for i in 0..50 = (49 * 50 / 2) + 100 = 1325.
    match state.shared_accumulator.load(Receive) == 1325u64 {
        true -> ok(),
        false -> bad()
    };
    machine ok() reaches |process|::StandardOutput {
        |console|::Console::write_line("INLINE_POOL_OK");
    }
    machine bad() reaches |process|::StandardOutput {
        |console|::Console::write_line("INLINE_POOL_BAD");
    }
}
"#,
    )
    .unwrap();
    fs::write(
        inline_directory.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
use {omega}/language/core/authority/process_authority.omg as process;
use {worker_pool}/worker_pool_state.omg as pool_state;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "inline_worker_pool_test" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 2] = [
        Build::service::<|core_wait|::WaitWake>(plan),
        Build::service::<|process|::StandardOutput>(plan)
    ];
    _ = |dependency|::add(plan, system, @reach[..]);
    let workers: DependencyDescription = |dependency|::from_source(Source::Path { location: "../worker-pool" });
    _ = |dependency|::add(plan, workers, @reach[0..1]);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::InlineRangeTask>(plan, linux_x86_64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::InlineRangeTask>(plan, linux_arm64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::InlineRangeTask>(plan, macos_arm64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::InlineRangeTask>(plan, macos_x86_64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::InlineRangeTask>(plan, windows_x86_64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::InlineRangeTask>(plan, windows_arm64);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
    let inline_output = scratch.path().join("inline_out");
    let inline_executable = build_target(&inline_directory, host_target(), &inline_output);
    let inline_native = Command::new(&inline_executable)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(
        inline_native.status.success(),
        "native failed: {}",
        show(&inline_native)
    );
    assert_eq!(inline_native.stdout, b"INLINE_POOL_OK\n");

    let inline_psi = Command::new(omega_executable())
        .current_dir(&inline_directory)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .stdin(Stdio::null())
        .args(["run", "--target", host_target(), "build.omg"])
        .output()
        .unwrap();
    assert!(
        inline_psi.status.success(),
        "Psi failed: {}",
        show(&inline_psi)
    );
    assert_eq!(inline_psi.stdout, inline_native.stdout);
}

#[test]
fn bulk_stdio_with_worker_pool_and_filesystem_builds_across_targets_and_runs_native_and_psi() {
    let scratch = TemporaryDirectory::create("omega_prism_bulk_stdio_worker_pool", false).unwrap();
    pool_package::stage(scratch.path(), "worker-pool");
    let application_directory = scratch.path().join("app");
    fs::create_dir(&application_directory).unwrap();
    let output_file = scratch.path().join("written.txt");
    let output_file_literal = output_file.to_str().unwrap().replace('\\', "\\\\");
    fs::write(
        application_directory.join("main.omg"),
        format!(
            r#"use {{system}}/console/console.omg;
use {{system}}/console/stderr.omg;
use {{system}}/filesystem/filesystem.omg as fs;
use {{system}}/filesystem/filesystem_host.omg as paths;
use {{worker_pool}}/worker_pool.omg as pool;
use {{worker_pool}}/worker_pool_state.omg as pool_state;
use {{omega}}/language/core/authority/filesystem_authority.omg as fsauth;
use {{omega}}/language/core/authority/process_authority.omg as process;
use {{omega}}/language/core/concurrency/wait_wake.omg as core_wait;

public PoolCheckTask satisfies |pool_state|::WorkerTask {{
    machine run(pool_st: @|pool_state|::WorkerPoolState, worker_id: u64, ticket: u64, task_arg: u64)
    reaches none
    terminates? {{
        let r: |pool_state|::WorkerRange = |pool_state|::range_for_ticket(pool_st, ticket);
        let _prev: u64 = pool_st.shared_accumulator.fetch_add((r.end - r.start) +% task_arg, ReceivePublish);
        let _w: u64 = worker_id;
    }}
}}

public machine main()
reaches |process|::StandardInput, |process|::StandardOutput, |process|::StandardError,
    |fsauth|::FilesystemContentRead, |fsauth|::FilesystemContentWrite,
    |fsauth|::FilesystemMetadataMutation, |fsauth|::FilesystemNamespaceMutation,
    |core_wait|::WaitWake
blocks? terminates? {{
    mutable state: |pool_state|::WorkerPoolState;
    |pool|::initialize(@mutable state);
    let job: |pool_state|::SharedBufferJob = |pool_state|::SharedBufferJob {{
        worker_count: 1u64,
        total_items: 10u64,
        chunk_size: 4u64,
        task_arg: 1u64
    }};
    |pool|::parallel_for_ranges_inline(@state, job);

    mutable buf: [u8; 64];
    let rd: |fs|::IoResult = blocks? |console|::Console::read_stdin_bytes(@mutable buf[..]);
    transition rd {{
        |fs|::IoResult::Ok {{ count }} -> blocks? handle_read(buf, count),
        _ -> emit_err("READ_ERR")
    }}

    machine handle_read(buf: [u8; 64], count: u64)
    reaches |process|::StandardOutput, |process|::StandardError,
        |fsauth|::FilesystemContentRead, |fsauth|::FilesystemContentWrite,
        |fsauth|::FilesystemMetadataMutation, |fsauth|::FilesystemNamespaceMutation
    blocks? terminates? {{
        transition count > 0u64 && count <= 64u64 {{
            true -> blocks? emit_all(buf, count),
            false -> emit_err("EMPTY")
        }}
    }}

    machine emit_all(buf: [u8; 64], n: u64)
    requires n > 0u64, n <= 64u64
    reaches |process|::StandardOutput, |process|::StandardError,
        |fsauth|::FilesystemContentRead, |fsauth|::FilesystemContentWrite,
        |fsauth|::FilesystemMetadataMutation, |fsauth|::FilesystemNamespaceMutation
    blocks? terminates? {{
        let p: @[u8] in |paths|::Path = "{output_file_literal}" as + |paths|::Path;
        let _fw: |fs|::UnitResult = blocks? |fs|::Filesystem::write_all(p, @buf[0..n]);
        let _ow: |fs|::IoResult = |console|::Console::write_stdout_bytes(@buf[0..n]);
        let _ew: |fs|::IoResult = |stderr|::ErrorConsole::write_stderr_bytes("STDERR_POOL_OK");
    }}

    machine emit_err(msg: @[u8]) reaches |process|::StandardError terminates? {{
        let _ew: |fs|::IoResult = |stderr|::ErrorConsole::write_stderr_bytes(msg);
    }}
}}
"#
        ),
    )
    .unwrap();
    fs::write(
        application_directory.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/filesystem_authority.omg as fsauth;
use {omega}/language/core/authority/process_authority.omg as process;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
use {worker_pool}/worker_pool_state.omg as pool_state;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "bulk_stdio_worker_pool_test" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 8] = [
        Build::service::<|process|::StandardInput>(plan),
        Build::service::<|process|::StandardOutput>(plan),
        Build::service::<|process|::StandardError>(plan),
        Build::service::<|fsauth|::FilesystemContentRead>(plan),
        Build::service::<|fsauth|::FilesystemContentWrite>(plan),
        Build::service::<|fsauth|::FilesystemMetadataMutation>(plan),
        Build::service::<|fsauth|::FilesystemNamespaceMutation>(plan),
        Build::service::<|core_wait|::WaitWake>(plan)
    ];
    _ = |dependency|::add(plan, system, @reach[..]);
    let workers: DependencyDescription = |dependency|::from_source(Source::Path { location: "../worker-pool" });
    _ = |dependency|::add(plan, workers, @reach[7..8]);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::PoolCheckTask>(plan, linux_x86_64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::PoolCheckTask>(plan, linux_arm64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::PoolCheckTask>(plan, macos_arm64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::PoolCheckTask>(plan, macos_x86_64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::PoolCheckTask>(plan, windows_x86_64);
    Build::select_provider::<|pool_state|::WorkerTask, |app|::PoolCheckTask>(plan, windows_arm64);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();

    let payload = b"bulk stdio + worker_pool ok!\n";
    for target in all_targets() {
        let output_directory = scratch.path().join(format!("out_{target}"));
        let executable_path = build_target(&application_directory, target, &output_directory);
        if target == host_target() {
            let mut child = Command::new(&executable_path)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child.stdin.take().unwrap().write_all(payload).unwrap();
            let native = child.wait_with_output().unwrap();
            assert!(native.status.success(), "native failed: {}", show(&native));
            assert_eq!(native.stdout, payload);
            assert_eq!(native.stderr, b"STDERR_POOL_OK");
            assert_eq!(fs::read(&output_file).unwrap(), payload);

            let mut psi_child = Command::new(omega_executable())
                .current_dir(&application_directory)
                .env("OMEGA_LIBRARY_ROOT", library_root())
                .args(["run", "--target", target, "build.omg"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            psi_child.stdin.take().unwrap().write_all(payload).unwrap();
            let psi = psi_child.wait_with_output().unwrap();
            assert!(psi.status.success(), "Psi failed: {}", show(&psi));
            assert_eq!(psi.stdout, native.stdout);
            assert_eq!(psi.stderr, native.stderr);
        }
    }
}

#[test]
fn interpreted_linux_cli_entry_borrows_forwarded_utf8_arguments() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/arguments/run/psi_linux_cli_entry");
    let scratch = TemporaryDirectory::create("linux-cli-entry", false).unwrap();
    let saved = scratch.path().join("cli.psi");
    let command = || {
        let mut command = Command::new(omega_executable());
        command
            .current_dir(&fixture)
            .env("OMEGA_LIBRARY_ROOT", library_root())
            .env_remove("OMEGA_HOST_PACKAGE_LOCK")
            .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3");
        command
    };
    let targets = ["linux_x86_64", "linux_arm64"];
    let mut emit = command();
    for target in targets {
        emit.args(["--target", target]);
    }
    let emitted = emit
        .args(["--emit-psi"])
        .arg(&saved)
        .arg("build.omg")
        .output()
        .unwrap();
    assert!(emitted.status.success(), "{}", show(&emitted));
    let publication = String::from_utf8_lossy(&emitted.stdout);
    let manifest = publication
        .lines()
        .find_map(|line| line.strip_prefix("Psi manifest "))
        .unwrap_or_else(|| panic!("missing manifest: {}", show(&emitted)));

    // A dropped argv would pass both successful cases. Require the same guest
    // traps for a wrong count and for a changed byte in a same-length string.
    for target in targets {
        for (program, trusted) in [
            (Path::new("build.omg"), false),
            (&saved, false),
            (&saved, true),
        ] {
            for (arguments, expected) in [
                (&[][..], 0),
                (&["a b", "", "é", ""][..], 0),
                (&["short"][..], 203),
                (&["a b", "", "ñ", ""][..], 203),
            ] {
                let mut run = command();
                run.args(["run", "--target", target]);
                if trusted {
                    run.args(["--trusted-artifact", manifest]);
                }
                let result = run.arg(program).arg("--").args(arguments).output().unwrap();
                assert_eq!(
                    result.status.code(),
                    Some(expected),
                    "{target} {program:?} trusted={trusted} {arguments:?}: {}",
                    show(&result)
                );
                if expected == 203 {
                    assert!(
                        String::from_utf8_lossy(&result.stderr).contains("Trap"),
                        "{}",
                        show(&result)
                    );
                }
            }
        }
    }
}

#[test]
fn zeroed_run_in_place_initialization_and_plain_retirement_agree_across_psi_and_native() {
    let scratch = TemporaryDirectory::create("omega_zeroed_run_in_place", false).unwrap();
    let application_directory = scratch.path().join("pos");
    fs::create_dir(&application_directory).unwrap();
    fs::write(
        application_directory.join("main.omg"),
        r#"use {omega}/language/core/authority/process_authority.omg as process;
use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {system}/console/console.omg as console;
use {system}/virtual_memory/pages.omg as pages;
use {system}/virtual_memory/virtual_memory.omg as vm;

public data Mode [copy] {
    case Idle;
    case Running(code: u64);
}

public data BigState {
    tag: u64;
    mode: Mode;
    words: [u64; 4096];
}

machine fail() reaches none crashes Trap ensures false {
    crash Trap;
}

public machine main()
reaches |vm|::OsPageMemory, |process|::StandardOutput
crashes? Trap crashes? Abort {
    match |pages|::allocate_zeroed::<BigState>(1u64) {
        |pages|::ZeroedAllocation::Ready { storage } -> with_big(move storage),
        |pages|::ZeroedAllocation::Failed -> fail()
    };

    machine fail_code(_code: i32) reaches none crashes? Trap {
        fail();
    }

    machine with_big(
        big_buf: |pages|::PageBuffer<BigState>
    )
    reaches |vm|::OsPageMemory, |process|::StandardOutput
    crashes? Trap crashes? Abort {
        mutable big_run: |pages|::PageBuffer<BigState> = move big_buf;
        let big_len: u64 = big_run.byte_length;
        let fit_ok: bool8 = check_big(@big_run);
        let mut_ok: bool8 = mutate_and_verify(@mutable big_run);
        let retired_big: |backing|::AcquiredRegion<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, |vm|::OsPageTicket> =
            |pages|::into_backing_plain::<BigState>(move big_run);
        let big_retire_ok: bool8 = retired_big.length == big_len;
        |vm|::VirtualMemoryHost::deallocate(move retired_big);

        // Undersized 4 KiB mapping cannot hold a >32 KiB BigState -> Rejected.
        match |vm|::VirtualMemoryHost::try_allocate(4096u64) {
            |vm|::VirtualMemoryResult::Ok { mapping } ->
                with_small(|vm|::forget_zeroed(move mapping), fit_ok && mut_ok && big_retire_ok),
            |vm|::VirtualMemoryResult::Failed { code } -> fail_code(code)
        };
    }

    machine with_small(
        small_ext: |backing|::AcquiredRegion<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, |vm|::OsPageTicket>,
        prior_ok: bool8
    )
    reaches |vm|::OsPageMemory, |process|::StandardOutput
    crashes? Trap crashes? Abort {
        let small_ok: bool8 = match |pages|::zero_initialize_mapping::<BigState>(move small_ext, 1u64) {
            |pages|::UnknownInitOutcome::Rejected { storage } -> {
                |vm|::VirtualMemoryHost::deallocate(move storage);
                true
            },
            |pages|::UnknownInitOutcome::Ready { storage } -> {
                |pages|::release_plain::<BigState>(move storage);
                false
            }
        };

        transition prior_ok && small_ok {
            true -> ok(),
            false -> fail()
        }
    }

    machine check_big(
        r: @|pages|::PageBuffer<BigState>
    ) -> bool8 reaches none {
        let ro0: @[BigState] = |pages|::as_slice(r);
        transition ro0.length == 1u64 {
            true -> verify_zeroed(ro0),
            false -> (false)
        }
    }

    machine verify_zeroed(ro0: @[BigState]) -> bool8
    requires ro0.length == 1u64
    reaches none {
        ro0[0].tag == 0u64 && ro0[0].words[0] == 0u64 && ro0[0].words[4095] == 0u64
    }

    machine mutate_and_verify(
        r: @mutable |pages|::PageBuffer<BigState>
    ) -> bool8 reaches none {
        let rw: @mutable [BigState] = |pages|::as_mut_slice(r);
        transition rw.length == 1u64 {
            true -> exercise_mut(rw),
            false -> (false)
        }
    }

    machine exercise_mut(rw: @mutable [BigState]) -> bool8
    requires rw.length == 1u64
    reaches none {
        rw[0].tag = 42u64;
        rw[0].mode = Mode::Running { code: 7u64 };
        mutate_ref(@mutable rw[0]);
        verify_ref(@rw[0])
    }

    machine mutate_ref(state: @mutable BigState) reaches none {
        state.words[0] = 111u64;
        state.words[4095] = 999u64;
    }

    machine verify_ref(state: @BigState) -> bool8 reaches none {
        let mode_ok: bool8 = match state.mode {
            Mode::Running { code } -> code == 7u64,
            _ -> false
        };
        mode_ok && state.tag == 42u64 && state.words[0] == 111u64 && state.words[4095] == 999u64
    }

    machine ok() reaches |process|::StandardOutput {
        |console|::Console::write_line("ZEROED_RUN_OK");
    }
}
"#,
    )
    .unwrap();
    fs::write(
        application_directory.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as process;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "zeroed_run_pos" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 2] = [
        Build::service::<|vm|::OsPageMemory>(plan),
        Build::service::<|process|::StandardOutput>(plan)
    ];
    _ = |dependency|::add(plan, system, @reach[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();

    let output_directory = scratch.path().join("out_all");
    let mut build_command = Command::new(omega_executable());
    build_command
        .current_dir(&application_directory)
        .env("OMEGA_LIBRARY_ROOT", library_root())
        .env_remove("OMEGA_HOST_PACKAGE_LOCK")
        .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
        .stdin(Stdio::null())
        .arg("build");
    for target in all_targets() {
        build_command.args(["--target", target]);
    }
    let build_output = build_command
        .args([
            "--build-dir",
            output_directory.to_str().unwrap(),
            "build.omg",
        ])
        .output()
        .unwrap();
    assert!(
        build_output.status.success(),
        "6-target build failed:\n{}",
        show(&build_output)
    );
    for target in all_targets() {
        let executable_path =
            output_directory
                .join(target)
                .join(if target.starts_with("windows") {
                    "zeroed_run_pos.exe"
                } else {
                    "zeroed_run_pos"
                });
        assert!(
            executable_path.is_file(),
            "missing native executable {}",
            executable_path.display()
        );
        if target == host_target() {
            let native = Command::new(&executable_path)
                .stdin(Stdio::null())
                .output()
                .unwrap();
            assert!(native.status.success(), "native failed: {}", show(&native));
            assert_eq!(native.stdout, b"ZEROED_RUN_OK\n");

            let psi = Command::new(omega_executable())
                .current_dir(&application_directory)
                .env("OMEGA_LIBRARY_ROOT", library_root())
                .stdin(Stdio::null())
                .args(["run", "--target", target, "build.omg"])
                .output()
                .unwrap();
            assert!(psi.status.success(), "Psi failed: {}", show(&psi));
            assert_eq!(psi.stdout, native.stdout);
        }
    }
}

#[test]
fn zeroed_run_checks_element_multiplicity_before_publication() {
    let scratch = TemporaryDirectory::create("omega_zeroed_run_elements", false).unwrap();
    // Negative twin: linear element type must be refused by pages::allocate_zeroed / adopt_zeroed.
    let negative_linear_directory = scratch.path().join("neg_linear");
    fs::create_dir(&negative_linear_directory).unwrap();
    fs::write(
        negative_linear_directory.join("main.omg"),
        r#"use {system}/virtual_memory/pages.omg as pages;
use {system}/virtual_memory/virtual_memory.omg as vm;

public data Ticket [linear] {
    id: u64;
}

public machine main() reaches |vm|::OsPageMemory crashes? Trap crashes? Abort {
    match |pages|::allocate_zeroed::<Ticket>(1u64) {
        |pages|::ZeroedAllocation::Ready { storage } -> |pages|::release_plain::<Ticket>(move storage),
        |pages|::ZeroedAllocation::Failed -> {}
    };
}
"#,
    )
    .unwrap();
    fs::write(
        negative_linear_directory.join("build.omg"),
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/virtual_memory/virtual_memory.omg as vm;
machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "neg_linear" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let reach: [BoundaryServiceReference; 1] = [Build::service::<|vm|::OsPageMemory>(plan)];
    _ = |dependency|::add(plan, system, @reach[..]);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, windows_arm64::ProgramEntry, |app|::main);
}
"#,
    )
    .unwrap();
    let check = |directory: &Path| {
        Command::new(omega_executable())
            .current_dir(directory)
            .env("OMEGA_LIBRARY_ROOT", library_root())
            .stdin(Stdio::null())
            .args(["--check", "--target", host_target(), "build.omg"])
            .output()
            .unwrap()
    };
    let negative_case_output = check(&negative_linear_directory);
    assert!(
        !negative_case_output.status.success(),
        "linear element type must be refused by adopt_zeroed / retire_plain"
    );
    assert!(
        show(&negative_case_output)
            .contains("core memory zero-initialization requires a plain zero-valid Value type"),
        "{}",
        show(&negative_case_output)
    );

    let plain = scratch.path().join("plain");
    fs::create_dir(&plain).unwrap();
    fs::copy(
        negative_linear_directory.join("build.omg"),
        plain.join("build.omg"),
    )
    .unwrap();
    let source = fs::read_to_string(negative_linear_directory.join("main.omg")).unwrap();
    fs::write(
        plain.join("main.omg"),
        source.replace("Ticket [linear]", "Ticket"),
    )
    .unwrap();
    let positive = check(&plain);
    assert!(positive.status.success(), "{}", show(&positive));

    let mismatch = scratch.path().join("mismatch");
    fs::create_dir(&mismatch).unwrap();
    fs::copy(plain.join("build.omg"), mismatch.join("build.omg")).unwrap();
    let source = fs::read_to_string(plain.join("main.omg")).unwrap();
    let changed = source
        .replace(
            "public data Ticket {\n    id: u64;\n}",
            "public data Ticket {\n    id: u64;\n}\npublic data OtherTicket {\n    id: u64;\n}",
        )
        .replace("release_plain::<Ticket>", "release_plain::<OtherTicket>");
    fs::write(mismatch.join("main.omg"), changed).unwrap();
    let mismatched = check(&mismatch);
    assert!(
        !mismatched.status.success(),
        "retirement must preserve element type"
    );
}
