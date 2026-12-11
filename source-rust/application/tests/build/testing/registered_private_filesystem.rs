//! Registered tests reopen their own files on both engines under an ordinary source boundary.
#![cfg(any(
    all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(target_os = "macos", target_arch = "aarch64"),
    all(
        target_os = "windows",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
))]

use platform_custody::temporary_directory::TemporaryDirectory;
use std::process::{Command, Output, Stdio};

#[cfg(target_os = "linux")]
const BUILD: &str = include_str!("../../fixtures/build/run/private_filesystem_group/build.omg");
#[cfg(target_os = "linux")]
const PROGRAM: &str = include_str!("../../fixtures/build/run/private_filesystem_group/main.omg");

#[cfg(any(
    target_os = "linux",
    all(target_os = "windows", target_arch = "x86_64")
))]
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
        "group.inputs.private_filesystem = true;\n    let plain: TestGroup = builder.tests.group::<|app|::Checks::plain>();\n    Build::select_provider::<|app|::FileCalls, |app|::LinuxX86FileCallsProvider>(builder, linux_x86_64, plain);\n    Build::select_provider::<|app|::FileCalls, |app|::LinuxArm64FileCallsProvider>(builder, linux_arm64, plain);",
    );
    let program = PROGRAM.replace("trait Checks {", "trait Checks {\n    machine plain() reaches FilesystemContentRead + FilesystemContentWrite + FilesystemMetadataMutation + FilesystemNamespaceMutation crashes? Trap;") + "\nmachine sibling_file() satisfies Checks::plain crashes? Trap { round_trip(67u8); }\n";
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
    const CONFIG: &str = include_str!("../../fixtures/build/run/registered_files/build.omg");
    const SOURCE: &str = include_str!("../../fixtures/build/run/registered_files/main.omg");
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
            "targets/windows_x86_64/filesystem_calling_plan.omg",
            "targets/windows_x86_64/filesystem_calling.omg",
        ] {
            let dest = directory.join(relative);
            std::fs::create_dir_all(dest.parent().unwrap()).unwrap();
            std::fs::copy(system.join(relative), dest).unwrap();
        }
    }

    #[test]
    fn cross_target_linux_private_files_run_in_psi_and_report_comparison_unavailable() {
        const CONFIG: &str = include_str!("../../fixtures/build/run/registered_files/build.omg");
        const SOURCE: &str = include_str!("../../fixtures/build/run/registered_files/main.omg");

        let available = run_with(CONFIG, SOURCE, "linux_x86_64", &["--tests"]);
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
        let wrong = run_with(&negative, SOURCE, "linux_x86_64", &["--tests"]);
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
use {omega}/language/core/process/external_binding.omg as native;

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
    mutable seed: [u8; 1] = [254u8];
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
use targets/windows_x86_64/filesystem_calling.omg as transfer_abi;
use {omega}/language/core/authority/filesystem_authority.omg as authority;

public boundary trait WinFs {
    machine create_file(path: @[u16; 32], access: u32, share: u32, security: u64, disposition: u32, flags: u32, template: u64) -> i64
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

trait Checks {
    machine file()
    reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation
    crashes? Trap;
}

machine first_file() satisfies Checks::file crashes? Trap { copy_seed(); }
machine second_file() satisfies Checks::file crashes? Trap { copy_seed(); }

machine copy_seed()
reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation
crashes? Trap
{
    mutable seed_path: [u16; 32];
    seed_path[0] = 115u16; // 's'
    seed_path[1] = 117u16; // 'u'
    seed_path[2] = 98u16;  // 'b'
    seed_path[3] = 47u16;  // '/'
    seed_path[4] = 115u16; // 's'
    seed_path[5] = 101u16; // 'e'
    seed_path[6] = 101u16; // 'e'
    seed_path[7] = 100u16; // 'd'
    let h_in: i64 = WinFs::create_file(@seed_path, 2147483648u32, 7u32, 0u64, 3u32, 0u32, 0u64);
    mutable read_buf: [u8; 1] = [0u8];
    mutable read_count: u32 = 0u32;
    let read_ok: i32 = WinTransfer::read_file(h_in, @mutable read_buf[..], @mutable read_count, 0u64);
    let closed_in: i32 = WinFs::close_handle(h_in);

    // Parent escape must fail with ERROR_ACCESS_DENIED (5).
    mutable escape: [u16; 32];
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
    mutable out_path: [u16; 32];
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
    mutable write_count: u32 = 0u32;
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
    machine failed() crashes? Trap { crash Trap; }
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

        let available = run_windows_private(WIN_BUILD, &["--tests"]);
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
        let wrong = run_windows_private(&negative, &["--tests"]);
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

#[cfg(any(
    all(target_os = "macos", target_arch = "aarch64"),
    all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(
        target_os = "windows",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
))]
mod delegated_filesystem_targets {
    use super::*;
    use std::path::{Path, PathBuf};

    fn repository_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("repository root")
            .to_path_buf()
    }

    fn host_target() -> &'static str {
        if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            "macos_arm64"
        } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            "linux_x86_64"
        } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
            "linux_arm64"
        } else if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
            "windows_x86_64"
        } else {
            "windows_arm64"
        }
    }

    fn system_private_build(system_path: &str, target: &str, extra_group: &str) -> String {
        format!(
            r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/authority/filesystem_authority.omg as authority;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "system_private_fs_tests" }};
    let system: DependencyDescription = |dependency|::from_source(Source::Path {{
        location: "{system_path}"
    }});
    let allowed: [BoundaryServiceReference; 6] = [
        Build::service::<|authority|::FilesystemContentRead>(builder),
        Build::service::<|authority|::FilesystemContentWrite>(builder),
        Build::service::<|authority|::FilesystemMetadataQuery>(builder),
        Build::service::<|authority|::FilesystemMetadataMutation>(builder),
        Build::service::<|authority|::FilesystemNamespaceMutation>(builder),
        Build::service::<|authority|::DirectoryEnumeration>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
    let group: TestGroup = builder.tests.group::<|app|::Checks::file>();
    group.inputs.private_filesystem = true;
    TestGroup::seed_file(group, "seed.txt", "S");
    TestGroup::expect_file(group, "seed.txt", "S");
    TestGroup::expect_missing(group, "missing");
{extra_group}
}}
"#
        )
    }

    const SYSTEM_PRIVATE_MAIN: &str = r#"use fs_tests.omg;
use {omega}/language/core/authority/filesystem_authority.omg as authority;

public trait Checks {
    machine file()
    blocks?
    reaches |authority|::DirectoryEnumeration
        + |authority|::FilesystemContentRead
        + |authority|::FilesystemContentWrite
        + |authority|::FilesystemMetadataMutation
        + |authority|::FilesystemMetadataQuery
        + |authority|::FilesystemNamespaceMutation
    crashes? Trap
    terminates?;
}

machine main() {}
"#;

    const SYSTEM_PRIVATE_TESTS: &str = r#"use main.omg as app;
use {omega}/language/core/authority/filesystem_authority.omg as authority;
use {system}/filesystem.omg;
use {system}/filesystem_host.omg as paths;

machine first_file() satisfies |app|::Checks::file blocks? crashes? Trap terminates? {
    blocks? exercise(65u8);
}

machine second_file() satisfies |app|::Checks::file blocks? crashes? Trap terminates? {
    blocks? exercise(66u8);
}

machine exercise(value: u8)
blocks?
reaches |authority|::DirectoryEnumeration
    + |authority|::FilesystemContentRead
    + |authority|::FilesystemContentWrite
    + |authority|::FilesystemMetadataMutation
    + |authority|::FilesystemMetadataQuery
    + |authority|::FilesystemNamespaceMutation
crashes? Trap
terminates?
{
    let made: |filesystem|::UnitResult = blocks? |filesystem|::Filesystem::create_dir("sub" as + |paths|::Path);
    transition made {
        |filesystem|::UnitResult::Ok -> blocks? create_file(value),
        _ -> failed()
    }

    machine create_file(value: u8) blocks? crashes? Trap terminates? {
        let opened: |filesystem|::OpenResult = blocks? |filesystem|::Filesystem::create_new("sub/note.txt" as + |paths|::Path);
        transition opened {
            |filesystem|::OpenResult::Ok { file } -> blocks? write_file(file, value),
            _ -> failed()
        }
    }

    machine write_file(file: |filesystem|::File, value: u8) blocks? crashes? Trap terminates? {
        let payload: [u8; 1] = [value];
        let written: |filesystem|::IoResult = blocks? |filesystem|::Filesystem::write(file, @payload[..]);
        let closed: |filesystem|::UnitResult = blocks? |filesystem|::Filesystem::close(file);
        transition written {
            |filesystem|::IoResult::Ok { count } -> blocks? check_write(count, closed, value),
            _ -> failed()
        }
    }

    machine check_write(count: u64, closed: |filesystem|::UnitResult, value: u8) blocks? crashes? Trap terminates? {
        transition closed {
            |filesystem|::UnitResult::Ok -> blocks? check_count(count, value),
            _ -> failed()
        }
    }

    machine check_count(count: u64, value: u8) blocks? crashes? Trap terminates? {
        transition count == 1 {
            true -> blocks? child_observe(value),
            _ -> failed()
        }
    }

    machine failed() crashes? Trap { crash Trap; }
}

// Child helper observes writes, metadata, directories, and canonicalization
// through the delegated private filesystem view.
machine child_observe(expected: u8)
blocks?
reaches |authority|::DirectoryEnumeration
    + |authority|::FilesystemContentRead
    + |authority|::FilesystemContentWrite
    + |authority|::FilesystemMetadataMutation
    + |authority|::FilesystemMetadataQuery
    + |authority|::FilesystemNamespaceMutation
crashes? Trap
terminates?
{
    mutable buf: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    let read: |filesystem|::IoResult = blocks? |filesystem|::Filesystem::read_all("sub/note.txt" as + |paths|::Path, @mutable buf[..], 4);
    transition read {
        |filesystem|::IoResult::Ok { count } -> blocks? check_bytes(count, buf[0], expected),
        _ -> failed()
    }

    machine check_bytes(count: u64, byte: u8, expected: u8) blocks? crashes? Trap terminates? {
        transition count == 1 && byte == expected {
            true -> blocks? check_meta(),
            _ -> failed()
        }
    }

    machine check_meta() blocks? crashes? Trap terminates? {
        let found: |filesystem|::MetadataResult = blocks? |filesystem|::Filesystem::metadata_path("sub/note.txt" as + |paths|::Path);
        transition found {
            |filesystem|::MetadataResult::Ok { meta } -> blocks? check_meta_len(meta),
            _ -> failed()
        }
    }

    machine check_meta_len(meta: |filesystem|::Metadata) blocks? crashes? Trap terminates? {
        transition meta.length == 1 {
            true -> blocks? check_dir(),
            _ -> failed()
        }
    }

    machine check_dir() blocks? crashes? Trap terminates? {
        let entries: |filesystem|::IoResult = blocks? |filesystem|::Filesystem::read_dir_count("sub" as + |paths|::Path);
        transition entries {
            |filesystem|::IoResult::Ok { count } -> blocks? check_dir_count(count),
            _ -> failed()
        }
    }

    machine check_dir_count(count: u64) blocks? crashes? Trap {
        transition count == 1 {
            true -> blocks? check_canonical(),
            _ -> failed()
        }
    }

    machine check_canonical() blocks? crashes? Trap {
        mutable canonical: [u8; 64];
        let resolved: |filesystem|::UnitResult = blocks? |filesystem|::Filesystem::canonicalize("sub/../sub/./note.txt" as + |paths|::Path, @mutable canonical[..]);
        transition resolved {
            |filesystem|::UnitResult::Ok -> blocks? check_canonical_bytes(canonical),
            _ -> failed()
        }
    }

    machine check_canonical_bytes(canonical: [u8; 64]) blocks? crashes? Trap {
        // Expect "/sub/note.txt\0"
        transition canonical[0] == 47u8
            && canonical[1] == 115u8
            && canonical[2] == 117u8
            && canonical[3] == 98u8
            && canonical[4] == 47u8
            && canonical[5] == 110u8
            && canonical[6] == 111u8
            && canonical[7] == 116u8
            && canonical[8] == 101u8
            && canonical[9] == 46u8
            && canonical[10] == 116u8
            && canonical[11] == 120u8
            && canonical[12] == 116u8
            && canonical[13] == 0u8
        {
            true -> blocks? check_missing_canonical(),
            _ -> failed()
        }
    }

    machine check_missing_canonical() blocks? crashes? Trap {
        mutable canonical: [u8; 64];
        let missing: |filesystem|::UnitResult = blocks? |filesystem|::Filesystem::canonicalize("missing" as + |paths|::Path, @mutable canonical[..]);
        transition missing {
            |filesystem|::UnitResult::Error { kind } -> check_not_found(kind),
            _ -> failed()
        }
    }

    machine check_not_found(kind: |filesystem|::ErrorKind) crashes? Trap {
        transition kind {
            |filesystem|::ErrorKind::NotFound -> passed(),
            _ -> failed()
        }
    }

    machine passed() {}
    machine failed() crashes? Trap { crash Trap; }
}
"#;

    fn run_system_private(
        build: &str,
        main_src: &str,
        tests_src: &str,
        target: &str,
        extra_flags: &[&str],
    ) -> Output {
        let directory = TemporaryDirectory::create("omega-system-private-files", false).unwrap();
        let root = directory.path();
        std::fs::write(root.join("build.omg"), build).unwrap();
        std::fs::write(root.join("main.omg"), main_src).unwrap();
        std::fs::write(root.join("fs_tests.omg"), tests_src).unwrap();
        std::fs::write(root.join("note.txt"), b"host sentinel").unwrap();
        let mut args = vec!["build"];
        if !extra_flags.contains(&"--compare-tests") {
            args.push("--tests");
        }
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

    #[test]
    fn system_private_filesystem_exercises_canonicalize_metadata_directories_and_io() {
        let system_path =
            crate::project::omega_path_literal(&repository_root().join("source/library/system"));
        let host = host_target();

        // Exercise all three POSIX hosted targets in Psi:
        // - `linux_x86_64` (syscalls + glibc `realpath@GLIBC_2.3` + `__errno_location@GLIBC_2.2.5`)
        // - `linux_arm64` (syscalls + glibc `realpath@GLIBC_2.17` + `__errno_location@GLIBC_2.17`)
        // - `macos_arm64` (`libSystem.B.dylib` `_realpath`, `___error`, metadata, dirs, I/O)
        for target in ["linux_x86_64", "linux_arm64", "macos_arm64"] {
            let build = system_private_build(&system_path, target, "");
            let available = run_system_private(
                &build,
                SYSTEM_PRIVATE_MAIN,
                SYSTEM_PRIVATE_TESTS,
                target,
                &[],
            );
            let report = String::from_utf8_lossy(&available.stderr);
            assert!(available.status.success(), "target={target}\n{report}");
            let native_unavailable = if target != host {
                Some("its target does not execute on this host")
            } else if target == "macos_arm64" {
                Some("the target has no private filesystem adapter")
            } else {
                None
            };
            for test in ["first_file", "second_file"] {
                let row = report
                    .lines()
                    .find(|row| row.contains(&format!("test `{test}` in group `Checks::file`")))
                    .unwrap_or_else(|| panic!("target={target}\n{report}"));
                assert!(row.contains("passed on Psi interpreter"), "{row}");
                if let Some(reason) = native_unavailable {
                    assert!(row.contains(reason), "{row}");
                }
            }

            let compared = run_system_private(
                &build,
                SYSTEM_PRIVATE_MAIN,
                SYSTEM_PRIVATE_TESTS,
                target,
                &["--compare-tests"],
            );
            let compare_report = String::from_utf8_lossy(&compared.stderr);
            if let Some(reason) = native_unavailable {
                assert!(
                    !compared.status.success(),
                    "target={target}\n{compare_report}"
                );
                for test in ["first_file", "second_file"] {
                    let row = compare_report
                        .lines()
                        .find(|row| row.contains(&format!("test `{test}` in group `Checks::file`")))
                        .unwrap_or_else(|| panic!("target={target}\n{compare_report}"));
                    assert!(
                        row.contains("passed on Psi interpreter")
                            && row.contains(reason)
                            && row.contains("native/Psi comparison unavailable"),
                        "{row}"
                    );
                }
            } else {
                for test in ["first_file", "second_file"] {
                    let row = compare_report
                        .lines()
                        .find(|row| row.contains(&format!("test `{test}` in group `Checks::file`")))
                        .unwrap_or_else(|| panic!("target={target}\n{compare_report}"));
                    assert!(row.contains("passed on Psi interpreter"), "{row}");
                    if compared.status.success() {
                        assert!(row.contains("native/Psi comparison agrees"), "{row}");
                    } else {
                        assert!(
                            row.contains("native: cannot start the test")
                                && row.contains("native/Psi comparison unavailable"),
                            "{row}"
                        );
                    }
                }
            }
        }

        // Exercise both Windows hosted targets (`windows_x86_64`, `windows_arm64`).
        // On a matching Windows host, Psi executes `system`'s `Filesystem` against
        // the confined mapped private directory while native reports no private adapter.
        // On non-matching hosts, both engines report their unavailability explicitly
        // after isolated-execution admission checks the Windows bindings.
        let windows_tests_src = SYSTEM_PRIVATE_TESTS.replace(
            "// Expect \"/sub/note.txt\\0\"\n        transition canonical[0] == 47u8\n            && canonical[1] == 115u8\n            && canonical[2] == 117u8\n            && canonical[3] == 98u8\n            && canonical[4] == 47u8\n            && canonical[5] == 110u8\n            && canonical[6] == 111u8\n            && canonical[7] == 116u8\n            && canonical[8] == 101u8\n            && canonical[9] == 46u8\n            && canonical[10] == 116u8\n            && canonical[11] == 120u8\n            && canonical[12] == 116u8\n            && canonical[13] == 0u8",
            "// Windows canonicalize returns a non-empty NUL-terminated normalized path.\n        transition canonical[0] != 0u8",
        );
        for target in ["windows_x86_64", "windows_arm64"] {
            let build = system_private_build(&system_path, target, "");
            let available =
                run_system_private(&build, SYSTEM_PRIVATE_MAIN, &windows_tests_src, target, &[]);
            let report = String::from_utf8_lossy(&available.stderr);
            if target == host {
                assert!(available.status.success(), "target={target}\n{report}");
                for test in ["first_file", "second_file"] {
                    let row = report
                        .lines()
                        .find(|row| row.contains(&format!("test `{test}` in group `Checks::file`")))
                        .unwrap_or_else(|| panic!("target={target}\n{report}"));
                    assert!(
                        row.contains("passed on Psi interpreter")
                            && row.contains("the target has no private filesystem adapter"),
                        "{row}"
                    );
                }
                let compared = run_system_private(
                    &build,
                    SYSTEM_PRIVATE_MAIN,
                    &windows_tests_src,
                    target,
                    &["--compare-tests"],
                );
                let compare_report = String::from_utf8_lossy(&compared.stderr);
                assert!(
                    !compared.status.success(),
                    "target={target}\n{compare_report}"
                );
                for test in ["first_file", "second_file"] {
                    let row = compare_report
                        .lines()
                        .find(|row| row.contains(&format!("test `{test}` in group `Checks::file`")))
                        .unwrap_or_else(|| panic!("target={target}\n{compare_report}"));
                    assert!(
                        row.contains("passed on Psi interpreter")
                            && row.contains("the target has no private filesystem adapter")
                            && row.contains("native/Psi comparison unavailable"),
                        "{row}"
                    );
                }
            } else {
                assert!(!available.status.success(), "target={target}\n{report}");
                for test in ["first_file", "second_file"] {
                    let row = report
                        .lines()
                        .find(|row| row.contains(&format!("test `{test}` in group `Checks::file`")))
                        .unwrap_or_else(|| panic!("target={target}\n{report}"));
                    assert!(
                        row.contains("has no runnable engine")
                            && row.contains(
                                "Psi interpreter: the target has no private filesystem adapter"
                            )
                            && row.contains("native: its target does not execute on this host"),
                        "target={target}\n{row}"
                    );
                }
            }
        }

        // Requiring an unavailable native private-filesystem engine must fail as incomplete.
        let required_native_build = system_private_build(
            &system_path,
            "macos_arm64",
            "    TestGroup::engine(group, macos_arm64, TestEngine::Native, TestEnginePolicy::Required);",
        );
        let required_native = run_system_private(
            &required_native_build,
            SYSTEM_PRIVATE_MAIN,
            SYSTEM_PRIVATE_TESTS,
            "macos_arm64",
            &[],
        );
        assert!(!required_native.status.success());
        let required_report = String::from_utf8_lossy(&required_native.stderr);
        let expected_native_reason = if host == "macos_arm64" {
            "the target has no private filesystem adapter"
        } else {
            "its target does not execute on this host"
        };
        for test in ["first_file", "second_file"] {
            let row = required_report
                .lines()
                .find(|row| row.contains(&format!("test `{test}` in group `Checks::file`")))
                .unwrap_or_else(|| panic!("{required_report}"));
            assert!(
                row.contains("passed on Psi interpreter")
                    && row.contains("required by the Build group but unavailable")
                    && row.contains(expected_native_reason),
                "{row}"
            );
        }

        // A sibling group without `private_filesystem = true` requesting raw host backing
        // must be rejected before test effects.
        let target = host_target();
        let build = system_private_build(
            &system_path,
            target,
            "    _ = builder.tests.group::<|app|::Checks::ungranted>();",
        );
        let main_with_ungranted = SYSTEM_PRIVATE_MAIN.replace(
            "public trait Checks {",
            "public trait Checks {\n    machine ungranted() blocks? reaches |authority|::FilesystemMetadataQuery crashes? Trap;",
        );
        let tests_with_ungranted = format!(
            "{SYSTEM_PRIVATE_TESTS}\nmachine ungranted_child() satisfies |app|::Checks::ungranted blocks? {{\n    mutable buf: [u8; 64];\n    _ = blocks? |filesystem|::Filesystem::canonicalize(\"seed.txt\" as + |paths|::Path, @mutable buf[..]);\n}}\n"
        );
        let rejected = run_system_private(
            &build,
            &main_with_ungranted,
            &tests_with_ungranted,
            target,
            &[],
        );
        assert!(!rejected.status.success());
        let output = String::from_utf8_lossy(&rejected.stderr);
        let row = output
            .lines()
            .find(|row| row.contains("test `ungranted_child` in group `Checks::ungranted`"))
            .unwrap_or_else(|| panic!("{output}"));
        assert!(
            row.contains("cannot be produced") && row.contains("isolated execution"),
            "{row}"
        );
    }

    #[test]
    fn delegated_filesystem_provider_compares_native_and_psi_with_child_view_and_app_retention() {
        let target = host_target();
        let kit_build = format!(
            r#"use main.omg as kit;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "delegated_fs_kit" }};
    Build::select_provider::<|kit|::DelegatedFs, |kit|::DefaultFs>(builder, {target});
}}
"#
        );
        const KIT_MAIN: &str = r#"public data VirtualFs [copy] {
    created: bool;
    stored: u8;
}

public boundary trait DelegatedFs {
    machine create_exclusive_and_write(fs: @mutable VirtualFs, byte: u8) -> bool reaches none;
    machine read_byte(fs: @VirtualFs) -> u8 reaches none;
}

public DefaultFs satisfies DelegatedFs {
    machine create_exclusive_and_write(fs: @mutable VirtualFs, byte: u8) -> bool reaches none {
        let _unused: u8 = byte;
        let _flag: bool = fs.created;
        false
    }
    machine read_byte(fs: @VirtualFs) -> u8 reaches none {
        let _flag: bool = fs.created;
        11u8
    }
}

public ApplicationFs satisfies DelegatedFs {
    machine create_exclusive_and_write(fs: @mutable VirtualFs, byte: u8) -> bool reaches none {
        let _unused: u8 = byte;
        let _flag: bool = fs.created;
        false
    }
    machine read_byte(fs: @VirtualFs) -> u8 reaches none {
        let _flag: bool = fs.created;
        99u8
    }
}

public TestPrivateFs satisfies DelegatedFs {
    machine create_exclusive_and_write(fs: @mutable VirtualFs, byte: u8) -> bool reaches none {
        transition fs.created {
            true -> false,
            false -> create(fs, byte)
        }
        machine create(fs: @mutable VirtualFs, value: u8) -> bool {
            fs.created = true;
            fs.stored = value;
            true
        }
    }
    machine read_byte(fs: @VirtualFs) -> u8 reaches none { fs.stored }
}
"#;
        let app_build = format!(
            r#"use main.omg as app;
use {{delegated_fs_kit}}/main.omg as fs_kit;
use {{omega}}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "delegated_fs_app" }};
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: "kit" }}));
    Build::select_provider::<|fs_kit|::DelegatedFs, |fs_kit|::ApplicationFs>(builder, {target}, CompositionMode::Fused);
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
    let fs_group: TestGroup = builder.tests.group::<|app|::Checks::file>();
    Build::select_provider::<|fs_kit|::DelegatedFs, |fs_kit|::TestPrivateFs>(builder, {target}, fs_group);
    _ = builder.tests.group::<|app|::Checks::pure>();
}}
"#
        );
        const APP_MAIN: &str = r#"use {delegated_fs_kit}/main.omg as fs_kit;

trait Checks {
    machine file() reaches none crashes? Trap;
    machine pure() reaches none crashes? Trap;
}

machine first_file() satisfies Checks::file crashes? Trap {
    write_and_delegate(65u8);
}

machine second_file() satisfies Checks::file crashes? Trap {
    write_and_delegate(66u8);
}

machine write_and_delegate(value: u8) reaches none crashes? Trap {
    mutable fs: |fs_kit|::VirtualFs = |fs_kit|::VirtualFs { created: false, stored: 0u8 };
    let created: bool = |fs_kit|::DelegatedFs::create_exclusive_and_write(@mutable fs, value);
    let duplicate: bool = |fs_kit|::DelegatedFs::create_exclusive_and_write(@mutable fs, 0u8);
    transition created && !duplicate {
        true -> child_observe(@fs, value),
        false -> failed()
    }
    machine failed() crashes? Trap { crash Trap; }
}

machine child_observe(fs: @|fs_kit|::VirtualFs, expected: u8) reaches none crashes? Trap {
    let observed: u8 = |fs_kit|::DelegatedFs::read_byte(fs);
    transition observed == expected {
        true -> passed(),
        false -> failed()
    }
    machine passed() {}
    machine failed() crashes? Trap { crash Trap; }
}

machine pure_check() satisfies Checks::pure {
    transition 2u32 + 3u32 == 5u32 {
        true -> passed(),
        false -> failed()
    }
    machine passed() {}
    machine failed() crashes? Trap { crash Trap; }
}

// Application root must retain ApplicationFs (99u8), not TestPrivateFs.
machine main() crashes? Trap {
    let fs: |fs_kit|::VirtualFs = |fs_kit|::VirtualFs { created: false, stored: 0u8 };
    let actual: u8 = |fs_kit|::DelegatedFs::read_byte(@fs);
    transition actual == 99u8 {
        true -> passed(),
        false -> failed()
    }
    machine passed() {}
    machine failed() crashes? Trap { crash Trap; }
}
"#;

        let directory = TemporaryDirectory::create("omega-delegated-fs", false).unwrap();
        let root = directory.path();
        let outputs = TemporaryDirectory::create("omega-delegated-fs-out", false).unwrap();
        std::fs::create_dir(root.join("kit")).unwrap();
        std::fs::write(root.join("kit/build.omg"), &kit_build).unwrap();
        std::fs::write(root.join("kit/main.omg"), KIT_MAIN).unwrap();
        std::fs::write(root.join("build.omg"), &app_build).unwrap();
        std::fs::write(root.join("main.omg"), APP_MAIN).unwrap();
        std::fs::write(root.join("note.txt"), b"host sentinel").unwrap();

        let build = Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["build", "--compare-tests", "--build-dir"])
            .arg(outputs.path())
            .args(["--target", target, "build.omg"])
            .current_dir(root)
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&build.stderr);
        assert!(build.status.success(), "{stderr}");
        for (test, group) in [
            ("first_file", "Checks::file"),
            ("second_file", "Checks::file"),
            ("pure_check", "Checks::pure"),
        ] {
            let row = stderr
                .lines()
                .find(|row| row.contains(&format!("test `{test}` in group `{group}`")))
                .unwrap_or_else(|| panic!("{stderr}"));
            assert!(
                row.contains("passed on Psi interpreter")
                    && row.contains("native/Psi comparison agrees"),
                "{row}"
            );
        }
        assert_eq!(
            std::fs::read(root.join("note.txt")).unwrap(),
            b"host sentinel"
        );

        let app_status = Command::new(outputs.path().join("omega-program"))
            .stdin(Stdio::null())
            .status()
            .expect("the published application runs");
        assert!(app_status.success(), "application exited with {app_status}");
    }
}
