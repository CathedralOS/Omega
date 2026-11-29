//! Registered tests reopen their own files on both engines under an ordinary source boundary.
#![cfg(any(
    all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(target_os = "windows", target_arch = "x86_64")
))]

use platform_custody::temporary_directory::TemporaryDirectory;
use std::process::{Command, Output, Stdio};

#[cfg(target_os = "linux")]
const BUILD: &str = include_str!("../fixtures/build/run/private_filesystem_group/build.omg");
#[cfg(target_os = "linux")]
const PROGRAM: &str = include_str!("../fixtures/build/run/private_filesystem_group/main.omg");

fn run_with(build: &str, program: &str, target: &str, extra_flags: &[&str]) -> Output {
    let directory = TemporaryDirectory::create("omega-private-files", false).unwrap();
    let root = directory.path();
    std::fs::write(root.join("build.omg"), build).unwrap();
    std::fs::write(root.join("main.omg"), program).unwrap();
    std::fs::write(root.join("note.txt"), b"host sentinel").unwrap();
    let mut args = vec!["build"];
    args.extend(extra_flags);
    args.extend(["--target", target, "build.omg"]);
    let result = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(&args)
        .current_dir(root)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(
        std::fs::read(root.join("note.txt")).unwrap(),
        b"host sentinel"
    );
    result
}

#[cfg(target_os = "linux")]
fn run(build: &str, program: &str, target: &str) -> Output {
    run_with(build, program, target, &["--compare-tests"])
}

#[cfg(target_os = "linux")]
#[test]
fn private_filesystems_are_fresh_per_test_and_engine() {
    let target = if cfg!(target_arch = "x86_64") {
        "linux_x86_64"
    } else {
        "linux_arm64"
    };
    let result = run(BUILD, PROGRAM, target);
    let output = String::from_utf8_lossy(&result.stderr);
    for test in ["first_file", "second_file"] {
        let row = output
            .lines()
            .find(|row| row.contains(&format!("test `{test}` in group `Checks::file`")))
            .unwrap_or_else(|| panic!("{output}"));
        assert!(row.contains("passed on Psi interpreter"), "{row}");
        if result.status.success() {
            assert!(row.contains("native/Psi comparison agrees"), "{row}");
        } else {
            // Restricted Linux hosts can refuse user or mount namespace setup before exec.
            assert!(
                row.contains("native: cannot start the test")
                    && (row.contains("Operation not permitted")
                        || row.contains("Read-only file system")
                        || row.contains("Permission denied"))
                    && row.contains("native/Psi comparison unavailable"),
                "{row}"
            );
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn private_backing_does_not_grant_a_sibling_group_the_same_operation() {
    let build = BUILD.replace(
        "group.inputs.private_filesystem = true;",
        "group.inputs.private_filesystem = true;\n    _ = builder.tests.group::<|app|::Checks::plain>();",
    );
    let program = PROGRAM.replace("trait Checks {", "trait Checks {\n    machine plain() reaches FilesystemContentRead + FilesystemContentWrite + FilesystemMetadataMutation + FilesystemNamespaceMutation crashes Trap;") + "\nmachine sibling_file() satisfies Checks::plain { round_trip(67u8); }\n";
    let target = if cfg!(target_arch = "x86_64") {
        "linux_arm64"
    } else {
        "linux_x86_64"
    };
    let result = run(&build, &program, target);
    assert!(!result.status.success());
    let output = String::from_utf8_lossy(&result.stderr);
    let sibling = output
        .lines()
        .find(|row| row.contains("test `sibling_file` in group `Checks::plain`"))
        .unwrap_or_else(|| panic!("{output}"));
    assert!(
        sibling.contains("cannot be produced") && sibling.contains("isolated execution"),
        "{sibling}"
    );
    for test in ["first_file", "second_file"] {
        let row = output
            .lines()
            .find(|row| row.contains(&format!("test `{test}` in group `Checks::file`")))
            .unwrap_or_else(|| panic!("{output}"));
        assert!(
            row.contains("passed on Psi interpreter")
                && row.contains("its target does not execute on this host"),
            "{row}"
        );
    }
}

#[cfg(target_os = "linux")]
#[test]
fn both_engines_observe_the_seeded_files_and_independently_judge_their_outputs() {
    const CONFIG: &str = include_str!("../fixtures/build/run/registered_files/build.omg");
    const SOURCE: &str = include_str!("../fixtures/build/run/registered_files/main.omg");
    let target = if cfg!(target_arch = "x86_64") {
        "linux_x86_64"
    } else {
        "linux_arm64"
    };
    let correct = run(CONFIG, SOURCE, target);
    let report = String::from_utf8_lossy(&correct.stderr);
    let negative = CONFIG
        .replace(
            r#"expect_missing(group, "missing")"#,
            r#"expect_file(group, "missing", "")"#,
        )
        .replace(
            r#"expect_file(group, "note.txt", "Z")"#,
            r#"expect_file(group, "note.txt", "X")"#,
        );
    let wrong = run(&negative, SOURCE, target);
    assert!(!wrong.status.success());
    let negative_report = String::from_utf8_lossy(&wrong.stderr);
    for test in ["first_file", "second_file"] {
        let needle = format!("test `{test}`");
        let row = report
            .lines()
            .find(|row| row.contains(&needle))
            .unwrap_or_else(|| panic!("{report}"));
        let failed = negative_report
            .lines()
            .find(|row| row.contains(&needle))
            .unwrap_or_else(|| panic!("{negative_report}"));
        assert!(row.contains("passed on Psi interpreter"), "{row}");
        assert!(
            failed.contains("failed on the Psi interpreter engine"),
            "{failed}"
        );
        assert!(
            failed.contains("file `missing` expected 0 bytes, observed missing"),
            "{failed}"
        );
        assert!(
            failed.contains("file `note.txt` differs at byte 0: expected 0x58, observed 0x5a"),
            "{failed}"
        );
        if correct.status.success() {
            assert!(row.contains("native/Psi comparison agrees"), "{row}");
            assert!(
                failed.contains("failed on the native engine")
                    && failed.contains("native/Psi comparison agrees"),
                "{failed}"
            );
        } else {
            assert!(
                row.contains("native: cannot start the test")
                    && (row.contains("Operation not permitted")
                        || row.contains("Read-only file system")
                        || row.contains("Permission denied")),
                "{row}"
            );
        }
    }
}

#[cfg(all(target_os = "windows", target_arch = "x86_64"))]
mod windows_tests {
    use super::*;
    use std::path::{Path, PathBuf};

    fn repository_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("repository root")
            .to_path_buf()
    }

    fn copy_transfer_calling_files(directory: &Path) {
        let system = repository_root().join("source/library/system");
        for relative in [
            "calling.omg",
            "targets/windows_x86_64/calling.omg",
            "targets/windows_x86_64/windows_filesystem_calling.omg",
            "windows_x86_64_filesystem_calling.omg",
        ] {
            let dest = directory.join(relative);
            std::fs::create_dir_all(dest.parent().unwrap()).unwrap();
            std::fs::copy(system.join(relative), dest).unwrap();
        }
    }

    #[test]
    fn cross_target_linux_private_files_run_in_psi_and_report_comparison_unavailable() {
        const CONFIG: &str = include_str!("../fixtures/build/run/registered_files/build.omg");
        const SOURCE: &str = include_str!("../fixtures/build/run/registered_files/main.omg");

        let available = run_with(CONFIG, SOURCE, "linux_x86_64", &[]);
        let report = String::from_utf8_lossy(&available.stderr);
        assert!(available.status.success(), "{report}");
        for test in ["first_file", "second_file"] {
            let row = report
                .lines()
                .find(|row| row.contains(&format!("test `{test}`")))
                .unwrap_or_else(|| panic!("{report}"));
            assert!(row.contains("passed on Psi interpreter"), "{row}");
            assert!(
                row.contains("its target does not execute on this host"),
                "{row}"
            );
        }

        let compared = run_with(CONFIG, SOURCE, "linux_x86_64", &["--compare-tests"]);
        let compare_report = String::from_utf8_lossy(&compared.stderr);
        assert!(!compared.status.success(), "{compare_report}");
        for test in ["first_file", "second_file"] {
            let row = compare_report
                .lines()
                .find(|row| row.contains(&format!("test `{test}`")))
                .unwrap_or_else(|| panic!("{compare_report}"));
            assert!(
                row.contains("passed on Psi interpreter")
                    && row.contains("native/Psi comparison unavailable"),
                "{row}"
            );
        }

        let negative = CONFIG
            .replace(
                r#"expect_missing(group, "missing")"#,
                r#"expect_file(group, "missing", "")"#,
            )
            .replace(
                r#"expect_file(group, "empty", "")"#,
                r#"expect_missing(group, "empty")"#,
            )
            .replace(
                r#"expect_file(group, "note.txt", "Z")"#,
                r#"expect_file(group, "note.txt", "X")"#,
            );
        let wrong = run_with(&negative, SOURCE, "linux_x86_64", &[]);
        let wrong_report = String::from_utf8_lossy(&wrong.stderr);
        assert!(!wrong.status.success(), "{wrong_report}");
        for test in ["first_file", "second_file"] {
            let row = wrong_report
                .lines()
                .find(|row| row.contains(&format!("test `{test}`")))
                .unwrap_or_else(|| panic!("{wrong_report}"));
            assert!(
                row.contains("file `missing` expected 0 bytes, observed missing")
                    && row.contains("file `empty` expected missing, observed 0 bytes")
                    && row.contains(
                        "file `note.txt` differs at byte 0: expected 0x58, observed 0x5a"
                    ),
                "{row}"
            );
        }
    }

    #[test]
    fn windows_private_filesystem_seeds_confines_and_distinguishes_absent_from_empty_in_psi() {
        const WIN_BUILD: &str = r#"use main.omg as app;
use {omega}/language/core/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "windows_registered_files" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::WinFs::create_file>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "CreateFileW"
        } });
    Build::bind_native::<|app|::WinFs::close_handle>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "CloseHandle"
        } });
    Build::bind_native::<|app|::WinFs::get_last_error>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "GetLastError"
        } });
    Build::bind_native::<|app|::WinTransfer::read_file>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "ReadFile"
        } });
    Build::bind_native::<|app|::WinTransfer::write_file>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "WriteFile"
        } });
    let group: TestGroup = builder.tests.group::<|app|::Checks::file>();
    group.inputs.private_filesystem = true;
    let mutable seed: [u8; 1] = [254u8];
    TestGroup::seed_file(group, "sub/seed", @seed[..]);
    seed[0] = 0u8;
    TestGroup::seed_file(group, "empty", "");
    TestGroup::expect_file(group, "empty", "");
    TestGroup::expect_missing(group, "missing");
    TestGroup::expect_file(group, "note.txt", "Z");
    TestGroup::observe_file(group, "sub/seed");
}
"#;
        const WIN_MAIN: &str = r#"use calling.omg as abi;
use windows_x86_64_filesystem_calling.omg as transfer_abi;
use {omega}/language/core/filesystem_authority.omg as authority;

public boundary trait WinFs {
    machine create_file(path: @[u16; 32], access: u32, share: u32, security: u64, disposition: u32, flags: u32, template: u64) -> i64
    requires security == 0 && template == 0
    reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation
    crashes none;
    machine close_handle(handle: i64) -> i32 reaches none crashes none;
    machine get_last_error() -> u32 reaches none crashes none;
}

public boundary trait WinTransfer: |abi|::Calling<|transfer_abi|::WindowsFilesystemTransferCalling> {
    machine read_file(handle: i64, bytes: @mutable [u8], transferred: @mutable u32, overlapped: u64) -> i32
    requires bytes.length <= 4294967295 && overlapped == 0
    reaches |authority|::FilesystemContentRead
    crashes none;
    machine write_file(handle: i64, bytes: @[u8], transferred: @mutable u32, overlapped: u64) -> i32
    requires bytes.length <= 4294967295 && overlapped == 0
    reaches |authority|::FilesystemContentWrite
    crashes none;
}

trait Checks {
    machine file()
    reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation
    crashes Trap;
}

machine first_file() satisfies Checks::file { copy_seed(); }
machine second_file() satisfies Checks::file { copy_seed(); }

machine copy_seed()
reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation
crashes Trap
{
    let mutable seed_path: [u16; 32];
    seed_path[0] = 115u16; // 's'
    seed_path[1] = 117u16; // 'u'
    seed_path[2] = 98u16;  // 'b'
    seed_path[3] = 47u16;  // '/'
    seed_path[4] = 115u16; // 's'
    seed_path[5] = 101u16; // 'e'
    seed_path[6] = 101u16; // 'e'
    seed_path[7] = 100u16; // 'd'
    let h_in: i64 = WinFs::create_file(@seed_path, 2147483648u32, 7u32, 0u64, 3u32, 0u32, 0u64);
    let mutable read_buf: [u8; 1] = [0u8];
    let mutable read_count: u32 = 0u32;
    let read_ok: i32 = WinTransfer::read_file(h_in, @mutable read_buf[..], @mutable read_count, 0u64);
    let closed_in: i32 = WinFs::close_handle(h_in);

    // Parent escape must fail with ERROR_ACCESS_DENIED (5).
    let mutable escape: [u16; 32];
    escape[0] = 46u16;  // '.'
    escape[1] = 46u16;  // '.'
    escape[2] = 47u16;  // '/'
    escape[3] = 110u16; // 'n'
    escape[4] = 111u16; // 'o'
    escape[5] = 116u16; // 't'
    escape[6] = 101u16; // 'e'
    let h_escape: i64 = WinFs::create_file(@escape, 2147483648u32, 7u32, 0u64, 3u32, 0u32, 0u64);
    let err_escape: u32 = WinFs::get_last_error();

    // Create note.txt exclusively (CREATE_NEW = 1) so shared state between tests would fail.
    let mutable out_path: [u16; 32];
    out_path[0] = 110u16; // 'n'
    out_path[1] = 111u16; // 'o'
    out_path[2] = 116u16; // 't'
    out_path[3] = 101u16; // 'e'
    out_path[4] = 46u16;  // '.'
    out_path[5] = 116u16; // 't'
    out_path[6] = 120u16; // 'x'
    out_path[7] = 116u16; // 't'
    let h_out: i64 = WinFs::create_file(@out_path, 1073741824u32, 7u32, 0u64, 1u32, 0u32, 0u64);
    let out_buf: [u8; 1] = [90u8];
    let mutable write_count: u32 = 0u32;
    let write_ok: i32 = WinTransfer::write_file(h_out, @out_buf[..], @mutable write_count, 0u64);
    let closed_out: i32 = WinFs::close_handle(h_out);

    transition h_in != -1 && read_ok != 0 && read_count == 1u32 && read_buf[0] == 254u8 && closed_in != 0
        && h_escape == -1 && err_escape == 5u32
        && h_out != -1 && write_ok != 0 && write_count == 1u32 && closed_out != 0
    {
        true -> passed(),
        _ -> failed()
    }
    machine passed() {}
    machine failed() crashes Trap { crash Trap; }
}

machine main() {}
"#;
        let run_windows_private = |build: &str, flags: &[&str]| -> Output {
            let directory = TemporaryDirectory::create("omega-win-private-files", false).unwrap();
            let root = directory.path();
            copy_transfer_calling_files(root);
            std::fs::write(root.join("build.omg"), build).unwrap();
            std::fs::write(root.join("main.omg"), WIN_MAIN).unwrap();
            std::fs::write(root.join("note.txt"), b"host sentinel").unwrap();
            let mut args = vec!["build"];
            args.extend(flags);
            args.extend(["--target", "windows_x86_64", "build.omg"]);
            let result = Command::new(env!("CARGO_BIN_EXE_omega"))
                .args(&args)
                .current_dir(root)
                .stdin(Stdio::null())
                .output()
                .unwrap();
            assert_eq!(
                std::fs::read(root.join("note.txt")).unwrap(),
                b"host sentinel"
            );
            result
        };

        let available = run_windows_private(WIN_BUILD, &[]);
        let report = String::from_utf8_lossy(&available.stderr);
        assert!(available.status.success(), "{report}");
        for test in ["first_file", "second_file"] {
            let row = report
                .lines()
                .find(|row| row.contains(&format!("test `{test}`")))
                .unwrap_or_else(|| panic!("{report}"));
            assert!(
                row.contains("passed on Psi interpreter")
                    && row.contains("the target has no private filesystem adapter"),
                "{row}"
            );
        }

        // Under --compare-tests, native is unavailable for private filesystems on Windows
        // so validation must fail as incomplete rather than silently passing.
        let compared = run_windows_private(WIN_BUILD, &["--compare-tests"]);
        let compare_report = String::from_utf8_lossy(&compared.stderr);
        assert!(!compared.status.success(), "{compare_report}");
        for test in ["first_file", "second_file"] {
            let row = compare_report
                .lines()
                .find(|row| row.contains(&format!("test `{test}`")))
                .unwrap_or_else(|| panic!("{compare_report}"));
            assert!(
                row.contains("passed on Psi interpreter")
                    && row.contains("the target has no private filesystem adapter")
                    && row.contains("native/Psi comparison unavailable"),
                "{row}"
            );
        }

        let negative = WIN_BUILD
            .replace(
                r#"expect_missing(group, "missing")"#,
                r#"expect_file(group, "missing", "")"#,
            )
            .replace(
                r#"expect_file(group, "empty", "")"#,
                r#"expect_missing(group, "empty")"#,
            )
            .replace(
                r#"expect_file(group, "note.txt", "Z")"#,
                r#"expect_file(group, "note.txt", "X")"#,
            );
        let wrong = run_windows_private(&negative, &[]);
        let wrong_report = String::from_utf8_lossy(&wrong.stderr);
        assert!(!wrong.status.success(), "{wrong_report}");
        for test in ["first_file", "second_file"] {
            let row = wrong_report
                .lines()
                .find(|row| row.contains(&format!("test `{test}`")))
                .unwrap_or_else(|| panic!("{wrong_report}"));
            assert!(
                row.contains("file `missing` expected 0 bytes, observed missing")
                    && row.contains("file `empty` expected missing, observed 0 bytes")
                    && row.contains(
                        "file `note.txt` differs at byte 0: expected 0x58, observed 0x5a"
                    ),
                "{row}"
            );
        }
    }
}
