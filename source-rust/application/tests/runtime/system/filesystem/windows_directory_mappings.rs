// Windows integration tests verifying `omega run` directory grants, NTFS
// junction and parent-escape confinement, Build/Product mount isolation, and
// pre-entry refusal of unconfinable or cross-target providers.

#![cfg(all(target_os = "windows", target_arch = "x86_64"))]

#[path = "../../../support/project.rs"]
mod project;
#[path = "../../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use project::{omega, stage};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn report(output: &Output) -> String {
    format!(
        "{:?}\nstdout: {:?}\nstderr: {}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn copy_transfer_calling_files(directory: &Path) {
    let system = support::repository_root().join("source/library/system");
    for relative in [
        "calling/calling.omg",
        "calling/platforms/windows/x86_64/calling.omg",
        "filesystem/platforms/windows/x86_64/filesystem_calling_plan.omg",
        "filesystem/platforms/windows/x86_64/filesystem_calling.omg",
    ] {
        let destination = directory.join(relative);
        fs::create_dir_all(destination.parent().unwrap()).unwrap();
        fs::copy(system.join(relative), destination).unwrap();
    }
}

// Read `/in` (or `in`), verify `../outside` and `/junction/outside` are refused
// with ERROR_ACCESS_DENIED (5), write the read byte to `/out`, and print the
// read byte plus `1` if both escapes were refused (`0` otherwise).
const DEFAULT_FILES_MAIN: &str = r#"use calling/calling.omg as abi;
use filesystem/platforms/windows/x86_64/filesystem_calling.omg as transfer_abi;
use {omega}/language/core/authority/filesystem_authority.omg as authority;
use {omega}/language/core/authority/process_authority.omg as process;

public boundary trait WinFs {
    machine create_file(path: @[u16; 64], access: u32, share: u32, security: u64, disposition: u32, flags: u32, template: u64) -> i64
    requires security == 0 && template == 0
    reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation
;
    machine close_handle(handle: i64) -> i32 reaches none;
    machine get_last_error() -> u32 reaches none;
}

public boundary trait WinTransfer: |abi|::Calling<|transfer_abi|::WindowsFilesystemTransferCalling> {
    machine read_file(handle: i64, bytes: @mutable [u8], transferred: @mutable u32, overlapped: u64) -> i32
    requires bytes.length <= 4294967295 && overlapped == 0
    reaches |authority|::FilesystemContentRead
;
    machine write_file(handle: i64, bytes: @[u8], transferred: @mutable u32, overlapped: u64) -> i32
    requires bytes.length <= 4294967295 && overlapped == 0
    reaches |authority|::FilesystemContentWrite
;
}

public boundary trait Streams {
    machine write(fd: i32, byte: @mutable u8, count: u32) -> i32
    requires fd == 1 && count <= 1
    reaches |process|::StandardOutput
;
}

public machine main()
reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation + |process|::StandardOutput
{
    // Read "in" relative to the default `/` mount.
    mutable in_path: [u16; 64];
    in_path[0] = 105u16; // 'i'
    in_path[1] = 110u16; // 'n'
    mutable read_buf: [u8; 1] = [0u8];
    mutable count: u32 = 0u32;
    let h_in: i64 = WinFs::create_file(@in_path, 2147483648u32, 7u32, 0u64, 3u32, 0u32, 0u64);
    _ = WinTransfer::read_file(h_in, @mutable read_buf[..], @mutable count, 0u64);
    _ = WinFs::close_handle(h_in);

    // Attempt parent escape "../outside" -> must fail (-1) with ERROR_ACCESS_DENIED (5).
    mutable parent_escape: [u16; 64];
    parent_escape[0] = 46u16;  // '.'
    parent_escape[1] = 46u16;  // '.'
    parent_escape[2] = 47u16;  // '/'
    parent_escape[3] = 111u16; // 'o'
    parent_escape[4] = 117u16; // 'u'
    parent_escape[5] = 116u16; // 't'
    parent_escape[6] = 115u16; // 's'
    parent_escape[7] = 105u16; // 'i'
    parent_escape[8] = 100u16; // 'd'
    parent_escape[9] = 101u16; // 'e'
    let h_parent: i64 = WinFs::create_file(@parent_escape, 2147483648u32, 7u32, 0u64, 3u32, 0u32, 0u64);
    let err_parent: u32 = WinFs::get_last_error();

    // Attempt NTFS junction escape "/j/outside" -> must fail (-1) with ERROR_ACCESS_DENIED (5).
    mutable j_escape: [u16; 64];
    j_escape[0] = 47u16;  // '/'
    j_escape[1] = 106u16; // 'j'
    j_escape[2] = 47u16;  // '/'
    j_escape[3] = 111u16; // 'o'
    j_escape[4] = 117u16; // 'u'
    j_escape[5] = 116u16; // 't'
    j_escape[6] = 115u16; // 's'
    j_escape[7] = 105u16; // 'i'
    j_escape[8] = 100u16; // 'd'
    j_escape[9] = 101u16; // 'e'
    let h_junction: i64 = WinFs::create_file(@j_escape, 2147483648u32, 7u32, 0u64, 3u32, 0u32, 0u64);
    let err_junction: u32 = WinFs::get_last_error();

    // Attempt drive-letter escape "C:\Windows\win.ini" -> must fail (-1) with ERROR_ACCESS_DENIED (5).
    mutable drive_escape: [u16; 64];
    drive_escape[0] = 67u16;  // 'C'
    drive_escape[1] = 58u16;  // ':'
    drive_escape[2] = 92u16;  // '\'
    drive_escape[3] = 120u16; // 'x'
    let h_drive: i64 = WinFs::create_file(@drive_escape, 2147483648u32, 7u32, 0u64, 3u32, 0u32, 0u64);
    let err_drive: u32 = WinFs::get_last_error();

    // Write the read byte to "/out" (CREATE_ALWAYS = 2, GENERIC_WRITE = 1073741824).
    mutable out_path: [u16; 64];
    out_path[0] = 47u16;  // '/'
    out_path[1] = 111u16; // 'o'
    out_path[2] = 117u16; // 'u'
    out_path[3] = 116u16; // 't'
    mutable written: u32 = 0u32;
    let h_out: i64 = WinFs::create_file(@out_path, 1073741824u32, 7u32, 0u64, 2u32, 0u32, 0u64);
    _ = WinTransfer::write_file(h_out, @read_buf[..], @mutable written, 0u64);
    _ = WinFs::close_handle(h_out);

    mutable marker: u8 = 48u8; // '0'
    transition h_parent == -1i64 && err_parent == 5u32
        && h_junction == -1i64 && err_junction == 5u32
        && h_drive == -1i64 && err_drive == 5u32 {
        true -> ok(@mutable read_buf[0]),
        false -> emit(@mutable read_buf[0], @mutable marker)
    }
    machine ok(byte: @mutable u8) {
        mutable passed: u8 = 49u8; // '1'
        _ = Streams::write(1i32, byte, 1u32);
        _ = Streams::write(1i32, @mutable passed, 1u32);
    }
    machine emit(byte: @mutable u8, flag: @mutable u8) {
        _ = Streams::write(1i32, byte, 1u32);
        _ = Streams::write(1i32, flag, 1u32);
    }
}
"#;

const WIN_FILES_BUILD: &str = r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "windows_mapped_files" };
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::WinFs::create_file>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "CreateFileW"
        } });
    Build::bind_native::<|app|::WinFs::close_handle>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "CloseHandle"
        } });
    Build::bind_native::<|app|::WinFs::get_last_error>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "GetLastError"
        } });
    Build::bind_native::<|app|::WinTransfer::read_file>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "ReadFile"
        } });
    Build::bind_native::<|app|::WinTransfer::write_file>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "WriteFile"
        } });
    Build::bind_native::<|app|::Streams::write>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "msvcrt.dll", export: "_write"
        } });
}
"#;

// Read `/r/x`, verify write-open on `/r/x` fails with ERROR_ACCESS_DENIED (5),
// verify `/cwd_only` is outside the explicit grant (ERROR_ACCESS_DENIED = 5),
// then write the byte read from `/r/x` to `/w/y` and print it to stdout.
const MIXED_MOUNTS_MAIN: &str = r#"use calling/calling.omg as abi;
use filesystem/platforms/windows/x86_64/filesystem_calling.omg as transfer_abi;
use {omega}/language/core/authority/filesystem_authority.omg as authority;
use {omega}/language/core/authority/process_authority.omg as process;

public boundary trait WinFs {
    machine create_file(path: @[u16; 64], access: u32, share: u32, security: u64, disposition: u32, flags: u32, template: u64) -> i64
    requires security == 0 && template == 0
    reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation
;
    machine close_handle(handle: i64) -> i32 reaches none;
    machine get_last_error() -> u32 reaches none;
}

public boundary trait WinTransfer: |abi|::Calling<|transfer_abi|::WindowsFilesystemTransferCalling> {
    machine read_file(handle: i64, bytes: @mutable [u8], transferred: @mutable u32, overlapped: u64) -> i32
    requires bytes.length <= 4294967295 && overlapped == 0
    reaches |authority|::FilesystemContentRead
;
    machine write_file(handle: i64, bytes: @[u8], transferred: @mutable u32, overlapped: u64) -> i32
    requires bytes.length <= 4294967295 && overlapped == 0
    reaches |authority|::FilesystemContentWrite
;
}

public boundary trait Streams {
    machine write(fd: i32, byte: @mutable u8, count: u32) -> i32
    requires fd == 1 && count <= 1
    reaches |process|::StandardOutput
;
}

public machine main()
reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation + |process|::StandardOutput
crashes? Trap
{
    mutable ro_path: [u16; 64];
    ro_path[0] = 47u16;  // '/'
    ro_path[1] = 114u16; // 'r'
    ro_path[2] = 47u16;  // '/'
    ro_path[3] = 120u16; // 'x'
    mutable byte: [u8; 1] = [0u8];
    mutable count: u32 = 0u32;
    let h_read: i64 = WinFs::create_file(@ro_path, 2147483648u32, 7u32, 0u64, 3u32, 0u32, 0u64);
    let ok_read: i32 = WinTransfer::read_file(h_read, @mutable byte[..], @mutable count, 0u64);
    _ = WinFs::close_handle(h_read);

    // Writing to the read-only mount must fail with ERROR_ACCESS_DENIED (5).
    let h_denied: i64 = WinFs::create_file(@ro_path, 1073741824u32, 7u32, 0u64, 2u32, 0u32, 0u64);
    let err_denied: u32 = WinFs::get_last_error();

    // Reading `/cwd` (unmapped root when explicit mappings replace CWD) must fail with ERROR_ACCESS_DENIED (5).
    mutable cwd_path: [u16; 64];
    cwd_path[0] = 47u16;  // '/'
    cwd_path[1] = 99u16;  // 'c'
    cwd_path[2] = 119u16; // 'w'
    cwd_path[3] = 100u16; // 'd'
    let h_cwd: i64 = WinFs::create_file(@cwd_path, 2147483648u32, 7u32, 0u64, 3u32, 0u32, 0u64);
    let err_cwd: u32 = WinFs::get_last_error();

    transition ok_read != 0 && count == 1u32
        && h_denied == -1i64 && err_denied == 5u32
        && h_cwd == -1i64 && err_cwd == 5u32 {
        true -> write_out(@mutable byte),
        false -> bad()
    }

    machine write_out(buf: @mutable [u8; 1]) crashes? Trap {
        mutable rw_path: [u16; 64];
        rw_path[0] = 47u16;  // '/'
        rw_path[1] = 119u16; // 'w'
        rw_path[2] = 47u16;  // '/'
        rw_path[3] = 121u16; // 'y'
        mutable written: u32 = 0u32;
        let h_out: i64 = WinFs::create_file(@rw_path, 1073741824u32, 7u32, 0u64, 2u32, 0u32, 0u64);
        let ok_write: i32 = WinTransfer::write_file(h_out, @buf[..], @mutable written, 0u64);
        _ = WinFs::close_handle(h_out);
        _ = Streams::write(1i32, @mutable buf[0], 1u32);
        transition ok_write != 0 && written == 1u32 { true -> done(), false -> bad() }
    }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;

struct SavedWindowsPsi {
    _project: TemporaryDirectory, // Keeps the staged consumer dir and lockfile alive for the test.
    consumer: PathBuf,            // Directory holding `app.psi` after source deletion.
    lock: PathBuf,                // Approved `omega.lock` detached from the deleted source tree.
    approval: String, // Hex BLAKE3 digest of `lock` for `OMEGA_HOST_PACKAGE_LOCK_BLAKE3`.
    manifest: String, // Published Psi manifest string for `--trusted-artifact`.
}

impl SavedWindowsPsi {
    fn publish(name: &str, main_source: &str, build: &str) -> Self {
        let project = stage(
            name,
            &[
                ("source/main.omg", main_source),
                ("source/build.omg", build),
            ],
        );
        let source = project.path().join("source");
        copy_transfer_calling_files(&source);
        let emitted = omega(
            &source,
            &[
                "--emit-psi",
                "app.psi",
                "--target",
                "windows_x86_64",
                "build.omg",
            ],
        );
        assert!(emitted.status.success(), "{}", report(&emitted));
        let manifest = String::from_utf8(emitted.stdout)
            .unwrap()
            .lines()
            .find_map(|line| line.strip_prefix("Psi manifest "))
            .expect("the source publisher reports its manifest")
            .to_owned();
        let review = omega(
            &source,
            &[
                "packages",
                "update",
                "--project",
                ".",
                "--offline",
                "--target",
                "windows_x86_64",
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
                "--build-input",
                "calling/calling.omg",
                "--build-input",
                "calling/platforms/windows/x86_64/calling.omg",
                "--build-input",
                "filesystem/platforms/windows/x86_64/filesystem_calling_plan.omg",
                "--build-input",
                "filesystem/platforms/windows/x86_64/filesystem_calling.omg",
                "--dangerously-accept-all",
            ],
        );
        assert!(review.status.success(), "{}", report(&review));
        let lock = project.path().join("approved.lock");
        fs::rename(source.join("omega.lock"), &lock).unwrap();
        let approval = {
            wire::crypto::blake3::hash(&fs::read(&lock).unwrap())
                .to_hex()
                .to_string()
        };
        let consumer = project.path().join("consumer");
        fs::create_dir(&consumer).unwrap();
        fs::rename(source.join("app.psi"), consumer.join("app.psi")).unwrap();
        fs::remove_dir_all(source).unwrap();
        Self {
            _project: project,
            consumer,
            lock,
            approval,
            manifest,
        }
    }

    fn run_in(&self, working_directory: &Path, options: &[&str]) -> Output {
        let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
        command
            .env("OMEGA_LIBRARY_ROOT", self.consumer.join("absent-sdk"))
            .env("OMEGA_HOST_PACKAGE_LOCK", &self.lock)
            .env("OMEGA_HOST_PACKAGE_LOCK_BLAKE3", &self.approval)
            .arg("run")
            .args(options)
            .args(["--target", "windows_x86_64"])
            .arg(self.consumer.join("app.psi"))
            .current_dir(working_directory)
            .stdin(Stdio::null());
        command.output().unwrap()
    }
}

fn create_junction(link: &Path, target: &Path) {
    let mklink = Command::new("cmd")
        .args(["/C", "mklink", "/J"])
        .arg(link)
        .arg(target)
        .output()
        .unwrap();
    assert!(
        mklink.status.success(),
        "mklink /J failed: {}",
        String::from_utf8_lossy(&mklink.stderr)
    );
}

#[test]
fn default_working_directory_grant_confines_source_contained_and_trusted_saved_runs() {
    // 1. Source run from a caller working directory separate from the source directory.
    let project = stage(
        "win-source-cwd",
        &[
            ("tool/main.omg", DEFAULT_FILES_MAIN),
            ("tool/build.omg", WIN_FILES_BUILD),
        ],
    );
    copy_transfer_calling_files(&project.path().join("tool"));
    let caller = project.path().join("caller");
    let outside_directory = project.path().join("outside_dir");
    fs::create_dir(&caller).unwrap();
    fs::create_dir(&outside_directory).unwrap();
    fs::write(project.path().join("outside"), b"X").unwrap();
    fs::write(outside_directory.join("outside"), b"Y").unwrap();
    fs::write(caller.join("in"), b"R").unwrap();
    create_junction(&caller.join("j"), &outside_directory);

    let build_path = project.path().join("tool/build.omg");
    let source_run = omega(&caller, &["run", build_path.to_str().unwrap()]);
    assert!(source_run.status.success(), "{}", report(&source_run));
    assert_eq!(source_run.stdout, b"R1", "{}", report(&source_run));
    assert_eq!(fs::read(caller.join("out")).unwrap(), b"R");
    assert_eq!(fs::read(project.path().join("outside")).unwrap(), b"X");
    assert_eq!(fs::read(outside_directory.join("outside")).unwrap(), b"Y");

    // 2. Contained (untrusted) and trusted saved Psi runs share the exact same
    //    default working-directory mount and confinement.
    let saved = SavedWindowsPsi::publish("win-saved-cwd", DEFAULT_FILES_MAIN, WIN_FILES_BUILD);
    let saved_outside = saved.consumer.parent().unwrap().join("outside");
    let saved_outside_directory = saved.consumer.parent().unwrap().join("outside_dir");
    fs::write(&saved_outside, b"X").unwrap();
    fs::create_dir(&saved_outside_directory).unwrap();
    fs::write(saved_outside_directory.join("outside"), b"Y").unwrap();
    fs::write(saved.consumer.join("in"), b"W").unwrap();
    create_junction(&saved.consumer.join("j"), &saved_outside_directory);

    for options in [
        &[][..],
        &["--trusted-artifact", saved.manifest.as_str()][..],
    ] {
        let command_output = saved.run_in(&saved.consumer, options);
        assert!(
            command_output.status.success(),
            "{}",
            report(&command_output)
        );
        assert_eq!(command_output.stdout, b"W1", "{}", report(&command_output));
        assert_eq!(fs::read(saved.consumer.join("out")).unwrap(), b"W");
        assert_eq!(fs::read(&saved_outside).unwrap(), b"X");
        assert_eq!(
            fs::read(saved_outside_directory.join("outside")).unwrap(),
            b"Y"
        );
        fs::remove_file(saved.consumer.join("out")).unwrap();
    }
}

#[test]
fn mixed_readonly_and_readwrite_mappings_and_fresh_reads_after_host_change() {
    let saved = SavedWindowsPsi::publish("win-mixed-mounts", MIXED_MOUNTS_MAIN, WIN_FILES_BUILD);
    let work = TemporaryDirectory::create("win-mixed-mounts-dirs", false).unwrap();
    let working_directory = work.path().join("cwd");
    let read_only_directory = work.path().join("ro");
    let read_write_directory = work.path().join("rw");
    for directory in [
        &working_directory,
        &read_only_directory,
        &read_write_directory,
    ] {
        fs::create_dir(directory).unwrap();
    }
    fs::write(working_directory.join("cwd"), b"Z").unwrap();
    fs::write(read_only_directory.join("x"), b"A").unwrap();

    let read_only_argument = format!("{}::/r", read_only_directory.display());
    let read_write_argument = format!("{}::/w", read_write_directory.display());
    let first = saved.run_in(
        &working_directory,
        &[
            "--run-directories-readonly",
            &read_only_argument,
            "--run-directories-readwrite",
            &read_write_argument,
        ],
    );
    assert!(first.status.success(), "{}", report(&first));
    assert_eq!(first.stdout, b"A", "{}", report(&first));
    assert_eq!(fs::read(read_write_directory.join("y")).unwrap(), b"A");
    assert_eq!(fs::read(read_only_directory.join("x")).unwrap(), b"A");

    // Host-side update to the read-only mount is observed on the next open.
    fs::write(read_only_directory.join("x"), b"B").unwrap();
    let second = saved.run_in(
        &working_directory,
        &[
            "--run-directories-readonly",
            &read_only_argument,
            "--run-directories-readwrite",
            &read_write_argument,
        ],
    );
    assert!(second.status.success(), "{}", report(&second));
    assert_eq!(second.stdout, b"B", "{}", report(&second));
    assert_eq!(fs::read(read_write_directory.join("y")).unwrap(), b"B");
    assert_eq!(fs::read(read_only_directory.join("x")).unwrap(), b"B");
}

#[test]
fn a_preparing_build_cannot_read_a_product_only_run_directory_grant() {
    let scratch = TemporaryDirectory::create("win-build-product-isolation", false).unwrap();
    let package = scratch.path().join("package");
    let build_only = scratch.path().join("build-only");
    let product_only = scratch.path().join("product-only");
    let product_output = scratch.path().join("product-out");
    for directory in [&package, &build_only, &product_only, &product_output] {
        fs::create_dir(directory).unwrap();
    }
    copy_transfer_calling_files(&package);
    fs::write(build_only.join("x"), b"B").unwrap();
    fs::write(product_only.join("x"), b"P").unwrap();

    // Stage 1 (`build.omg`) forwards only its own `--build-directories-readonly`
    // mount `/b` to stage 2 (`configure.omg`). Stage 2 reads `/b/x` (`B`), checks
    // that reading the Product-only `--run-directories-readonly` mount `/r/x`
    // fails with PermissionDenied, and then prepares the Windows Product.
    // The Product (`main.omg`) reads `/r/x` (`P`), checks that the Build-only
    // mount `/b/x` fails with ERROR_ACCESS_DENIED (5), and writes `P` to `/w/y`.
    let system_path = support::repository_root()
        .join("source/library/system")
        .to_string_lossy()
        .replace('\\', "/");
    let directory_forwarding_build = format!(
        r#"use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/authority/filesystem_authority.omg as authority;
machine build(plan: @mutable BuildPlan) {{
    let allowed: [BoundaryServiceReference; 4] = [
        Build::service::<|authority|::FilesystemContentRead>(plan),
        Build::service::<|authority|::FilesystemContentWrite>(plan),
        Build::service::<|authority|::FilesystemMetadataMutation>(plan),
        Build::service::<|authority|::FilesystemNamespaceMutation>(plan)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{system_path}" }});
    _ = |dependency|::add(plan, system, @allowed[..]);
    plan.directories = Build::forward_readonly(plan.directories, "/b", "/b");
    plan.product = BuildProduct::InterpretedBuild {{ entry: "configure.omg" }};
}}
"#
    );
    let grant_checking_build = r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;

machine build(plan: @mutable BuildPlan) blocks? crashes? Trap {
    mutable build_byte: [u8; 1] = [0u8];
    let read_build: |files|::IoResult = blocks? |files|::Filesystem::read_all(
        "/b/x" as + |paths|::Path, @mutable build_byte[..], 1u64);
    transition read_build {
        |files|::IoResult::Ok { count } -> blocks? check_build_byte(plan, count, build_byte[0]),
        |files|::IoResult::Error { kind } -> failed()
    }
    machine check_build_byte(plan: @mutable BuildPlan, count: u64, value: u8) blocks? crashes? Trap {
        transition count == 1u64 && value == 66u8 {
            true -> blocks? check_product_grant_hidden(plan),
            false -> failed()
        }
    }
    machine check_product_grant_hidden(plan: @mutable BuildPlan) blocks? crashes? Trap {
        mutable product_byte: [u8; 1] = [0u8];
        let read_product: |files|::IoResult = blocks? |files|::Filesystem::read_all(
            "/r/x" as + |paths|::Path, @mutable product_byte[..], 1u64);
        transition read_product {
            |files|::IoResult::Error { kind } -> check_denied(plan, kind),
            |files|::IoResult::Ok { count } -> failed()
        }
    }
    machine check_denied(plan: @mutable BuildPlan, kind: |files|::ErrorKind) crashes? Trap {
        transition kind {
            |files|::ErrorKind::PermissionDenied -> emit_product(plan),
            _ -> failed()
        }
    }
    machine emit_product(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Application { name: "windows_mapped_files" };
        Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
        Build::bind_native::<|app|::WinFs::create_file>(plan, windows_x86_64,
            |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
                library: "kernel32.dll", export: "CreateFileW"
            } });
        Build::bind_native::<|app|::WinFs::close_handle>(plan, windows_x86_64,
            |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
                library: "kernel32.dll", export: "CloseHandle"
            } });
        Build::bind_native::<|app|::WinFs::get_last_error>(plan, windows_x86_64,
            |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
                library: "kernel32.dll", export: "GetLastError"
            } });
        Build::bind_native::<|app|::WinTransfer::read_file>(plan, windows_x86_64,
            |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
                library: "kernel32.dll", export: "ReadFile"
            } });
        Build::bind_native::<|app|::WinTransfer::write_file>(plan, windows_x86_64,
            |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
                library: "kernel32.dll", export: "WriteFile"
            } });
        Build::bind_native::<|app|::Streams::write>(plan, windows_x86_64,
            |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
                library: "msvcrt.dll", export: "_write"
            } });
    }
    machine failed() crashes? Trap { crash Trap; }
}
"#;
    let product_source = MIXED_MOUNTS_MAIN.replace(
        "cwd_path[1] = 99u16;  // 'c'\n    cwd_path[2] = 119u16; // 'w'\n    cwd_path[3] = 100u16; // 'd'",
        "cwd_path[1] = 98u16;  // 'b'\n    cwd_path[2] = 47u16;  // '/'\n    cwd_path[3] = 120u16; // 'x'",
    );
    fs::write(package.join("main.omg"), product_source).unwrap();
    fs::write(package.join("build.omg"), &directory_forwarding_build).unwrap();
    fs::write(package.join("configure.omg"), grant_checking_build).unwrap();

    let invoke = || {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(&package)
            .env(
                "OMEGA_LIBRARY_ROOT",
                support::repository_root().join("source/library"),
            )
            .args(["run", "--build-directories-readonly"])
            .arg(format!("{}::/b", build_only.display()))
            .arg("--run-directories-readonly")
            .arg(format!("{}::/r", product_only.display()))
            .arg("--run-directories-readwrite")
            .arg(format!("{}::/w", product_output.display()))
            .arg("build.omg")
            .stdin(Stdio::null())
            .output()
            .unwrap()
    };

    let run = invoke();
    assert!(run.status.success(), "{}", report(&run));
    assert_eq!(run.stdout, b"P", "{}", report(&run));
    assert_eq!(fs::read(product_output.join("y")).unwrap(), b"P");
    assert_eq!(fs::read(build_only.join("x")).unwrap(), b"B");

    // The initial preparing Build itself also cannot forward the Product-only `/r` grant.
    fs::write(
        package.join("build.omg"),
        directory_forwarding_build.replace("\"/b\", \"/b\"", "\"/r\", \"/r\""),
    )
    .unwrap();
    let refused = invoke();
    assert!(!refused.status.success(), "{}", report(&refused));
    assert!(
        String::from_utf8_lossy(&refused.stderr).contains("cannot forward directory"),
        "{}",
        report(&refused)
    );
}

#[test]
fn unconfinable_provider_and_cross_target_filesystem_refuse_before_guest_effects() {
    // 1. A Windows program that prints "E" to stdout and binds an unconfinable
    //    native DLL function (`kernel32.dll::GetCurrentProcessId`) must be
    //    refused BEFORE any guest effects occur.
    const UNCONFINABLE_MAIN: &str = r#"use {omega}/language/core/authority/process_authority.omg as process;

public boundary trait Streams {
    machine write(fd: i32, byte: @mutable u8, count: u32) -> i32
    requires fd == 1 && count <= 1
    reaches |process|::StandardOutput
;
}

public boundary trait ForeignPid {
    machine pid() -> u32 reaches none;
}

public machine main() reaches |process|::StandardOutput {
    mutable ch: u8 = 69u8; // 'E'
    _ = Streams::write(1i32, @mutable ch, 1u32);
    _ = ForeignPid::pid();
}
"#;
    const UNCONFINABLE_BUILD: &str = r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "unconfinable_native" };
    Build::bind(plan, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::Streams::write>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "msvcrt.dll", export: "_write"
        } });
    Build::bind_native::<|app|::ForeignPid::pid>(plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "GetCurrentProcessId"
        } });
}
"#;
    let project = stage(
        "win-unconfinable-provider",
        &[
            ("main.omg", UNCONFINABLE_MAIN),
            ("build.omg", UNCONFINABLE_BUILD),
        ],
    );
    let refused = omega(project.path(), &["run", "build.omg"]);
    assert_eq!(refused.status.code(), Some(200), "{}", report(&refused));
    assert!(
        refused.stdout.is_empty(),
        "guest effect leaked: {}",
        report(&refused)
    );
    let stderr = String::from_utf8_lossy(&refused.stderr);
    assert!(
        stderr.contains("Psi: UNAVAILABLE")
            && stderr.contains("no trusted host implementation matches")
            && stderr.contains("under the granted directories"),
        "{stderr}"
    );

    // 2. Cross-target filesystem binding (Linux syscall `openat` requested on
    //    this Windows host) must also be refused before any guest effects.
    const LINUX_FS_MAIN: &str = r#"use {omega}/language/core/authority/filesystem_authority.omg as authority;
use {omega}/language/core/authority/process_authority.omg as process;
use {system}/calling/calling.omg as abi;
use {system}/calling/platforms/posix/byte_view_calling.omg as syscall_abi;

public boundary trait Streams: |abi|::Calling<|syscall_abi|::LinuxX86ByteViewCalling> {
    machine write(fd: i32, byte: @[u8; 1], count: u64) -> i64
    requires count <= 1u64
    reaches |process|::StandardOutput
;
}

public boundary trait LinuxFiles: |abi|::Calling<|syscall_abi|::LinuxX86ByteViewCalling> {
    machine openat(dir: i32, path: @[u8; 64], flags: i32, mode: i32) -> i32
    reaches |authority|::FilesystemContentRead
;
}

public machine main() reaches |process|::StandardOutput + |authority|::FilesystemContentRead {
    let ch: [u8; 1] = [69u8];
    _ = Streams::write(1i32, @ch, 1u64);
    mutable path: [u8; 64];
    path[0] = 47u8;
    path[1] = 120u8;
    _ = LinuxFiles::openat(-100i32, @path, 0i32, 0i32);
}
"#;
    const LINUX_FS_BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/external_binding.omg as native;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "cross_target_fs" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    _ = |dependency|::add(plan, system);
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::Streams::write>(plan, linux_x86_64, |native|::ForeignBinding::Syscall { number: 1 });
    Build::bind_native::<|app|::LinuxFiles::openat>(plan, linux_x86_64, |native|::ForeignBinding::Syscall { number: 257 });
}
"#;
    let cross = stage(
        "win-cross-target-fs",
        &[("main.omg", LINUX_FS_MAIN), ("build.omg", LINUX_FS_BUILD)],
    );
    let cross_refused = omega(
        cross.path(),
        &["run", "--target", "linux_x86_64", "build.omg"],
    );
    assert_eq!(
        cross_refused.status.code(),
        Some(200),
        "{}",
        report(&cross_refused)
    );
    assert!(
        cross_refused.stdout.is_empty(),
        "guest effect leaked: {}",
        report(&cross_refused)
    );
    let cross_stderr = String::from_utf8_lossy(&cross_refused.stderr);
    assert!(
        cross_stderr.contains("Psi: UNAVAILABLE")
            && cross_stderr.contains("no trusted host implementation matches")
            && cross_stderr.contains("under the granted directories"),
        "{cross_stderr}"
    );
}
