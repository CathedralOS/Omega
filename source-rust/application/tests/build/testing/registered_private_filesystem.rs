// Verifies isolated per-test private filesystems, seeded/expected file assertions, and delegated filesystem providers across Psi and native engines.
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

use super::project;
use std::process::Output;

#[cfg(target_os = "linux")]
const PRIVATE_FS_BUILD: &str =
    include_str!("../../fixtures/build/run/private_filesystem_group/build.omg");
#[cfg(target_os = "linux")]
const PRIVATE_FS_PROGRAM: &str =
    include_str!("../../fixtures/build/run/private_filesystem_group/main.omg");
const FILE_TEST_NAMES: &[&str] = &["first_file", "second_file"];
const HOST_SENTINEL_BYTES: &[u8] = b"host sentinel";

fn find_test_row<'report>(
    report: &'report str,
    test_name: &str,
    group_name: Option<&str>,
    context: &str,
) -> &'report str {
    let needle = match group_name {
        Some(group) => format!("test `{test_name}` in group `{group}`"),
        None => format!("test `{test_name}`"),
    };
    report
        .lines()
        .find(|line| line.contains(&needle))
        .unwrap_or_else(|| panic!("{context}: missing row `{needle}`:\n{report}"))
}

fn assert_file_rows_contain(
    report: &str,
    group_name: Option<&str>,
    expected_fragments: &[&str],
    context: &str,
) {
    for test_name in FILE_TEST_NAMES {
        let row = find_test_row(report, test_name, group_name, context);
        for expected_fragment in expected_fragments {
            assert!(
                row.contains(expected_fragment),
                "{context}: missing `{expected_fragment}` in row:\n{row}"
            );
        }
    }
}

#[cfg(target_os = "linux")]
fn assert_linux_namespace_refusal(row: &str) {
    // Restricted Linux hosts can refuse user or mount namespace setup before exec.
    assert!(
        row.contains("native: cannot start the test")
            && (row.contains("Operation not permitted")
                || row.contains("Read-only file system")
                || row.contains("Permission denied")),
        "{row}"
    );
}

fn run_private_filesystem_project(
    directory_prefix: &str,
    project_files: &[(&str, &str)],
    target_name: &str,
    extra_flags: &[&str],
) -> Output {
    let scratch_directory = project::stage(directory_prefix, project_files);
    let project_root = scratch_directory.path();
    std::fs::write(project_root.join("note.txt"), HOST_SENTINEL_BYTES).unwrap();
    let mut arguments = vec!["build"];
    arguments.extend(extra_flags);
    arguments.extend(["--target", target_name, "build.omg"]);
    let output = project::omega(project_root, &arguments);
    assert_eq!(
        std::fs::read(project_root.join("note.txt")).unwrap(),
        HOST_SENTINEL_BYTES
    );
    output
}

#[cfg(any(
    target_os = "linux",
    all(target_os = "windows", target_arch = "x86_64")
))]
fn run_with(
    build_source: &str,
    program_source: &str,
    target_name: &str,
    extra_flags: &[&str],
) -> Output {
    run_private_filesystem_project(
        "omega-private-files",
        &[("build.omg", build_source), ("main.omg", program_source)],
        target_name,
        extra_flags,
    )
}

#[cfg(target_os = "linux")]
fn run_compare(build_source: &str, program_source: &str, target_name: &str) -> Output {
    run_with(
        build_source,
        program_source,
        target_name,
        &["--compare-tests"],
    )
}

#[cfg(target_os = "linux")]
#[test]
fn private_filesystems_are_fresh_per_test_and_engine() {
    let target_name = project::host_target_name();
    let result = run_compare(PRIVATE_FS_BUILD, PRIVATE_FS_PROGRAM, target_name);
    let report = String::from_utf8_lossy(&result.stderr);
    for test_name in FILE_TEST_NAMES {
        let row = find_test_row(&report, test_name, Some("Checks::file"), target_name);
        assert!(row.contains("passed on Psi interpreter"), "{row}");
        if result.status.success() {
            assert!(row.contains("native/Psi comparison agrees"), "{row}");
        } else {
            assert_linux_namespace_refusal(row);
            assert!(row.contains("native/Psi comparison unavailable"), "{row}");
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn private_backing_does_not_grant_a_sibling_group_the_same_operation() {
    let build_source = PRIVATE_FS_BUILD.replace(
        "group.inputs.private_filesystem = true;",
        "group.inputs.private_filesystem = true;\n    let plain: TestGroup = builder.tests.group::<|app|::Checks::plain>();\n    Build::select_provider::<|app|::FileCalls, |app|::LinuxX86FileCallsProvider>(builder, linux_x86_64, plain);\n    Build::select_provider::<|app|::FileCalls, |app|::LinuxArm64FileCallsProvider>(builder, linux_arm64, plain);",
    );
    let program_source = PRIVATE_FS_PROGRAM.replace(
        "trait Checks {",
        "trait Checks {\n    machine plain() reaches FilesystemContentRead + FilesystemContentWrite + FilesystemMetadataMutation + FilesystemNamespaceMutation crashes? Trap;",
    ) + "\nmachine sibling_file() satisfies Checks::plain crashes? Trap { round_trip(67u8); }\n";
    let cross_target = if cfg!(target_arch = "x86_64") {
        "linux_arm64"
    } else {
        "linux_x86_64"
    };
    let result = run_compare(&build_source, &program_source, cross_target);
    assert!(!result.status.success());
    let report = String::from_utf8_lossy(&result.stderr);
    let sibling_row = find_test_row(&report, "sibling_file", Some("Checks::plain"), cross_target);
    assert!(
        sibling_row.contains("cannot be produced") && sibling_row.contains("isolated execution"),
        "{sibling_row}"
    );
    assert_file_rows_contain(
        &report,
        Some("Checks::file"),
        &[
            "passed on Psi interpreter",
            "its target does not execute on this host",
        ],
        cross_target,
    );
}

#[cfg(target_os = "linux")]
#[test]
fn both_engines_observe_the_seeded_files_and_independently_judge_their_outputs() {
    const CONFIG: &str = include_str!("../../fixtures/build/run/registered_files/build.omg");
    const SOURCE: &str = include_str!("../../fixtures/build/run/registered_files/main.omg");
    let target_name = project::host_target_name();
    let correct = run_compare(CONFIG, SOURCE, target_name);
    let report = String::from_utf8_lossy(&correct.stderr);
    let negative_config = CONFIG
        .replace(
            r#"expect_missing(group, "missing")"#,
            r#"expect_file(group, "missing", "")"#,
        )
        .replace(
            r#"expect_file(group, "note.txt", "Z")"#,
            r#"expect_file(group, "note.txt", "X")"#,
        );
    let wrong = run_compare(&negative_config, SOURCE, target_name);
    assert!(!wrong.status.success());
    let negative_report = String::from_utf8_lossy(&wrong.stderr);
    for test_name in FILE_TEST_NAMES {
        let row = find_test_row(&report, test_name, None, "positive");
        let failed = find_test_row(&negative_report, test_name, None, "negative");
        assert!(row.contains("passed on Psi interpreter"), "{row}");
        for expected_fragment in [
            "failed on the Psi interpreter engine",
            "file `missing` expected 0 bytes, observed missing",
            "file `note.txt` differs at byte 0: expected 0x58, observed 0x5a",
        ] {
            assert!(failed.contains(expected_fragment), "{failed}");
        }
        if correct.status.success() {
            assert!(row.contains("native/Psi comparison agrees"), "{row}");
            assert!(
                failed.contains("failed on the native engine")
                    && failed.contains("native/Psi comparison agrees"),
                "{failed}"
            );
        } else {
            assert_linux_namespace_refusal(row);
        }
    }
}

#[cfg(all(target_os = "windows", target_arch = "x86_64"))]
mod windows_tests {
    use super::*;
    use std::path::Path;

    fn copy_transfer_calling_files(directory: &Path) {
        let system_directory = project::library_root_directory().join("system");
        for relative_path in [
            "calling/calling.omg",
            "calling/platforms/shared_c_abi.omg",
            "calling/platforms/windows/x86_64/calling.omg",
            "filesystem/platforms/windows/x86_64/filesystem_calling_plan.omg",
            "filesystem/platforms/windows/x86_64/filesystem_calling.omg",
        ] {
            let destination = directory.join(relative_path);
            std::fs::create_dir_all(destination.parent().unwrap()).unwrap();
            std::fs::copy(system_directory.join(relative_path), destination).unwrap();
        }
    }

    fn invert_file_expectations(base_build: &str) -> String {
        base_build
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
            )
    }

    const EXPECTED_NEGATIVE_FRAGMENTS: &[&str] = &[
        "file `missing` expected 0 bytes, observed missing",
        "file `empty` expected missing, observed 0 bytes",
        "file `note.txt` differs at byte 0: expected 0x58, observed 0x5a",
    ];

    #[test]
    fn cross_target_linux_private_files_run_in_psi_and_report_comparison_unavailable() {
        const CONFIG: &str = include_str!("../../fixtures/build/run/registered_files/build.omg");
        const SOURCE: &str = include_str!("../../fixtures/build/run/registered_files/main.omg");

        let available = run_with(CONFIG, SOURCE, "linux_x86_64", &["--tests"]);
        let report = String::from_utf8_lossy(&available.stderr);
        assert!(available.status.success(), "{report}");
        assert_file_rows_contain(
            &report,
            None,
            &[
                "passed on Psi interpreter",
                "its target does not execute on this host",
            ],
            "available",
        );

        let compared = run_with(CONFIG, SOURCE, "linux_x86_64", &["--compare-tests"]);
        let compare_report = String::from_utf8_lossy(&compared.stderr);
        assert!(!compared.status.success(), "{compare_report}");
        assert_file_rows_contain(
            &compare_report,
            None,
            &[
                "passed on Psi interpreter",
                "native/Psi comparison unavailable",
            ],
            "compare",
        );

        let negative_config = invert_file_expectations(CONFIG);
        let wrong = run_with(&negative_config, SOURCE, "linux_x86_64", &["--tests"]);
        let wrong_report = String::from_utf8_lossy(&wrong.stderr);
        assert!(!wrong.status.success(), "{wrong_report}");
        assert_file_rows_contain(&wrong_report, None, EXPECTED_NEGATIVE_FRAGMENTS, "negative");
    }

    #[test]
    fn windows_private_filesystem_seeds_confines_and_distinguishes_absent_from_empty_in_psi() {
        let dll_bindings = [
            ("WinFs::create_file", "CreateFileW"),
            ("WinFs::close_handle", "CloseHandle"),
            ("WinFs::get_last_error", "GetLastError"),
            ("WinTransfer::read_file", "ReadFile"),
            ("WinTransfer::write_file", "WriteFile"),
        ]
        .iter()
        .map(|(member, export)| {
            format!(
                "    Build::bind_native::<|app|::{member}>(builder, windows_x86_64, |native|::ForeignBinding::DllImport {{ import: |native|::DllImport::PeByName {{ library: \"kernel32.dll\", export: \"{export}\" }} }});"
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
        let win_build = format!(
            r#"use main.omg as app;
use {{omega}}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "windows_registered_files" }};
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
{dll_bindings}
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
}}
"#
        );
        let utf16_init = |array_name: &str, text: &str| {
            let mut statements = format!("    mutable {array_name}: [u16; 32];\n    ");
            statements.push_str(
                &text
                    .bytes()
                    .enumerate()
                    .map(|(index, byte)| format!("{array_name}[{index}] = {byte}u16;"))
                    .collect::<Vec<_>>()
                    .join(" "),
            );
            statements
        };
        let win_main = format!(
            r#"use calling/calling.omg as abi;
use filesystem/platforms/windows/x86_64/filesystem_calling.omg as transfer_abi;
use {{omega}}/language/core/authority/filesystem_authority.omg as authority;

public boundary trait WinFs {{
    machine create_file(path: @[u16; 32], access: u32, share: u32, security: u64, disposition: u32, flags: u32, template: u64) -> i64
    requires security == 0 && template == 0
    reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation;
    machine close_handle(handle: i64) -> i32 reaches none;
    machine get_last_error() -> u32 reaches none;
}}
public boundary trait WinTransfer: |abi|::Calling<|transfer_abi|::WindowsFilesystemTransferCalling> {{
    machine read_file(handle: i64, bytes: @mutable [u8], transferred: @mutable u32, overlapped: u64) -> i32
    requires bytes.length <= 4294967295 && overlapped == 0 reaches |authority|::FilesystemContentRead;
    machine write_file(handle: i64, bytes: @[u8], transferred: @mutable u32, overlapped: u64) -> i32
    requires bytes.length <= 4294967295 && overlapped == 0 reaches |authority|::FilesystemContentWrite;
}}
trait Checks {{
    machine file() reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation crashes? Trap;
}}
machine first_file() satisfies Checks::file crashes? Trap {{ copy_seed(); }}
machine second_file() satisfies Checks::file crashes? Trap {{ copy_seed(); }}

machine copy_seed()
reaches |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemNamespaceMutation
crashes? Trap {{
{seed_init}
    let h_in: i64 = WinFs::create_file(@seed_path, 2147483648u32, 7u32, 0u64, 3u32, 0u32, 0u64);
    mutable read_buf: [u8; 1] = [0u8];
    mutable read_count: u32 = 0u32;
    let read_ok: i32 = WinTransfer::read_file(h_in, @mutable read_buf[..], @mutable read_count, 0u64);
    let closed_in: i32 = WinFs::close_handle(h_in);
    // Parent escape must fail with ERROR_ACCESS_DENIED (5).
{escape_init}
    let h_escape: i64 = WinFs::create_file(@escape, 2147483648u32, 7u32, 0u64, 3u32, 0u32, 0u64);
    let err_escape: u32 = WinFs::get_last_error();
    // Create note.txt exclusively (CREATE_NEW = 1) so shared state between tests would fail.
{out_init}
    let h_out: i64 = WinFs::create_file(@out_path, 1073741824u32, 7u32, 0u64, 1u32, 0u32, 0u64);
    let out_buf: [u8; 1] = [90u8];
    mutable write_count: u32 = 0u32;
    let write_ok: i32 = WinTransfer::write_file(h_out, @out_buf[..], @mutable write_count, 0u64);
    let closed_out: i32 = WinFs::close_handle(h_out);
    transition h_in != -1 && read_ok != 0 && read_count == 1u32 && read_buf[0] == 254u8 && closed_in != 0
        && h_escape == -1 && err_escape == 5u32
        && h_out != -1 && write_ok != 0 && write_count == 1u32 && closed_out != 0
    {{ true -> passed(), _ -> failed() }}
    machine passed() {{}}
    machine failed() crashes? Trap {{ crash Trap; }}
}}
machine main() {{}}
"#,
            seed_init = utf16_init("seed_path", "sub/seed"),
            escape_init = utf16_init("escape", "../note"),
            out_init = utf16_init("out_path", "note.txt"),
        );
        let run_windows_private = |build_source: &str, flags: &[&str]| -> Output {
            let scratch_directory = project::stage(
                "omega-win-private-files",
                &[("build.omg", build_source), ("main.omg", &win_main)],
            );
            let project_root = scratch_directory.path();
            copy_transfer_calling_files(project_root);
            std::fs::write(project_root.join("note.txt"), HOST_SENTINEL_BYTES).unwrap();
            let mut arguments = vec!["build"];
            arguments.extend(flags);
            arguments.extend(["--target", "windows_x86_64", "build.omg"]);
            let output = project::omega(project_root, &arguments);
            assert_eq!(
                std::fs::read(project_root.join("note.txt")).unwrap(),
                HOST_SENTINEL_BYTES
            );
            output
        };

        let available = run_windows_private(&win_build, &["--tests"]);
        let report = String::from_utf8_lossy(&available.stderr);
        assert!(available.status.success(), "{report}");
        assert_file_rows_contain(
            &report,
            None,
            &[
                "passed on Psi interpreter",
                "the target has no private filesystem adapter",
            ],
            "windows available",
        );

        // Under --compare-tests, native is unavailable for private filesystems on Windows
        // so validation must fail as incomplete rather than silently passing.
        let compared = run_windows_private(&win_build, &["--compare-tests"]);
        let compare_report = String::from_utf8_lossy(&compared.stderr);
        assert!(!compared.status.success(), "{compare_report}");
        assert_file_rows_contain(
            &compare_report,
            None,
            &[
                "passed on Psi interpreter",
                "the target has no private filesystem adapter",
                "native/Psi comparison unavailable",
            ],
            "windows compare",
        );

        let negative_build = invert_file_expectations(&win_build);
        let wrong = run_windows_private(&negative_build, &["--tests"]);
        let wrong_report = String::from_utf8_lossy(&wrong.stderr);
        assert!(!wrong.status.success(), "{wrong_report}");
        assert_file_rows_contain(
            &wrong_report,
            None,
            EXPECTED_NEGATIVE_FRAGMENTS,
            "windows negative",
        );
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
    use platform_custody::temporary_directory::TemporaryDirectory;

    fn system_private_build(system_path: &str, target_name: &str, extra_group: &str) -> String {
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
    Build::bind(builder, {target_name}::ProgramEntry, |app|::main);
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
    machine file() blocks? reaches |authority|::DirectoryEnumeration + |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemMetadataQuery + |authority|::FilesystemNamespaceMutation crashes? Trap terminates?;
}
machine main() {}
"#;

    const SYSTEM_PRIVATE_TESTS: &str = r#"use main.omg as app;
use {omega}/language/core/authority/filesystem_authority.omg as authority;
use {system}/filesystem/filesystem.omg;
use {system}/filesystem/filesystem_host.omg as paths;

machine first_file() satisfies |app|::Checks::file blocks? crashes? Trap terminates? { blocks? exercise(65u8); }
machine second_file() satisfies |app|::Checks::file blocks? crashes? Trap terminates? { blocks? exercise(66u8); }

machine exercise(value: u8) blocks?
reaches |authority|::DirectoryEnumeration + |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemMetadataQuery + |authority|::FilesystemNamespaceMutation
crashes? Trap terminates? {
    let made: |filesystem|::UnitResult = blocks? |filesystem|::Filesystem::create_dir("sub" as + |paths|::Path);
    transition made { |filesystem|::UnitResult::Ok -> blocks? create_file(value), _ -> failed() }
    machine create_file(value: u8) blocks? crashes? Trap terminates? {
        let opened: |filesystem|::OpenResult = blocks? |filesystem|::Filesystem::create_new("sub/note.txt" as + |paths|::Path);
        transition opened { |filesystem|::OpenResult::Ok { file } -> blocks? write_file(file, value), _ -> failed() }
    }
    machine write_file(file: |filesystem|::File, value: u8) blocks? crashes? Trap terminates? {
        let payload: [u8; 1] = [value];
        let written: |filesystem|::IoResult = blocks? |filesystem|::Filesystem::write(file, @payload[..]);
        let closed: |filesystem|::UnitResult = blocks? |filesystem|::Filesystem::close(file);
        transition written { |filesystem|::IoResult::Ok { count } -> blocks? check_write(count, closed, value), _ -> failed() }
    }
    machine check_write(count: u64, closed: |filesystem|::UnitResult, value: u8) blocks? crashes? Trap terminates? {
        transition closed { |filesystem|::UnitResult::Ok -> blocks? check_count(count, value), _ -> failed() }
    }
    machine check_count(count: u64, value: u8) blocks? crashes? Trap terminates? {
        transition count == 1 { true -> blocks? child_observe(value), _ -> failed() }
    }
    machine failed() crashes? Trap { crash Trap; }
}

// Child helper observes writes, metadata, directories, and canonicalization through the delegated private filesystem view.
machine child_observe(expected: u8) blocks?
reaches |authority|::DirectoryEnumeration + |authority|::FilesystemContentRead + |authority|::FilesystemContentWrite + |authority|::FilesystemMetadataMutation + |authority|::FilesystemMetadataQuery + |authority|::FilesystemNamespaceMutation
crashes? Trap terminates? {
    mutable buf: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    let read: |filesystem|::IoResult = blocks? |filesystem|::Filesystem::read_all("sub/note.txt" as + |paths|::Path, @mutable buf[..], 4);
    transition read { |filesystem|::IoResult::Ok { count } -> blocks? check_bytes(count, buf[0], expected), _ -> failed() }
    machine check_bytes(count: u64, byte: u8, expected: u8) blocks? crashes? Trap terminates? {
        transition count == 1 && byte == expected { true -> blocks? check_meta(), _ -> failed() }
    }
    machine check_meta() blocks? crashes? Trap terminates? {
        let found: |filesystem|::MetadataResult = blocks? |filesystem|::Filesystem::metadata_path("sub/note.txt" as + |paths|::Path);
        transition found { |filesystem|::MetadataResult::Ok { meta } -> blocks? check_meta_len(meta), _ -> failed() }
    }
    machine check_meta_len(meta: |filesystem|::Metadata) blocks? crashes? Trap terminates? {
        transition meta.length == 1 { true -> blocks? check_dir(), _ -> failed() }
    }
    machine check_dir() blocks? crashes? Trap terminates? {
        let entries: |filesystem|::IoResult = blocks? |filesystem|::Filesystem::read_dir_count("sub" as + |paths|::Path);
        transition entries { |filesystem|::IoResult::Ok { count } -> blocks? check_dir_count(count), _ -> failed() }
    }
    machine check_dir_count(count: u64) blocks? crashes? Trap {
        transition count == 1 { true -> blocks? check_canonical(), _ -> failed() }
    }
    machine check_canonical() blocks? crashes? Trap {
        mutable canonical: [u8; 64];
        let resolved: |filesystem|::UnitResult = blocks? |filesystem|::Filesystem::canonicalize("sub/../sub/./note.txt" as + |paths|::Path, @mutable canonical[..]);
        transition resolved { |filesystem|::UnitResult::Ok -> blocks? check_canonical_bytes(canonical), _ -> failed() }
    }
    machine check_canonical_bytes(canonical: [u8; 64]) blocks? crashes? Trap {
        // Expect "/sub/note.txt\0"
        transition canonical[0] == 47u8 && canonical[1] == 115u8 && canonical[2] == 117u8 && canonical[3] == 98u8
            && canonical[4] == 47u8 && canonical[5] == 110u8 && canonical[6] == 111u8 && canonical[7] == 116u8
            && canonical[8] == 101u8 && canonical[9] == 46u8 && canonical[10] == 116u8 && canonical[11] == 120u8
            && canonical[12] == 116u8 && canonical[13] == 0u8
        { true -> blocks? check_missing_canonical(), _ -> failed() }
    }
    machine check_missing_canonical() blocks? crashes? Trap {
        mutable canonical: [u8; 64];
        let missing: |filesystem|::UnitResult = blocks? |filesystem|::Filesystem::canonicalize("missing" as + |paths|::Path, @mutable canonical[..]);
        transition missing { |filesystem|::UnitResult::Error { kind } -> check_not_found(kind), _ -> failed() }
    }
    machine check_not_found(kind: |filesystem|::ErrorKind) crashes? Trap {
        transition kind { |filesystem|::ErrorKind::NotFound -> passed(), _ -> failed() }
    }
    machine passed() {}
    machine failed() crashes? Trap { crash Trap; }
}
"#;

    fn run_system_private(
        build_source: &str,
        main_source: &str,
        tests_source: &str,
        target_name: &str,
        extra_flags: &[&str],
    ) -> Output {
        let mut flags = Vec::with_capacity(extra_flags.len() + 1);
        if !extra_flags.contains(&"--compare-tests") {
            flags.push("--tests");
        }
        flags.extend_from_slice(extra_flags);
        run_private_filesystem_project(
            "omega-system-private-files",
            &[
                ("build.omg", build_source),
                ("main.omg", main_source),
                ("fs_tests.omg", tests_source),
            ],
            target_name,
            &flags,
        )
    }

    #[test]
    fn system_private_filesystem_exercises_canonicalize_metadata_directories_and_io() {
        let system_path =
            project::omega_path_literal(&project::library_root_directory().join("system"));
        let host_target = project::host_target_name();

        // Exercise all three POSIX hosted targets in Psi:
        // - `linux_x86_64` (syscalls + glibc `realpath@GLIBC_2.3` + `__errno_location@GLIBC_2.2.5`)
        // - `linux_arm64` (syscalls + glibc `realpath@GLIBC_2.17` + `__errno_location@GLIBC_2.17`)
        // - `macos_arm64` (`libSystem.B.dylib` `_realpath`, `___error`, metadata, dirs, I/O)
        for target_name in ["linux_x86_64", "linux_arm64", "macos_arm64"] {
            let build_source = system_private_build(&system_path, target_name, "");
            let available = run_system_private(
                &build_source,
                SYSTEM_PRIVATE_MAIN,
                SYSTEM_PRIVATE_TESTS,
                target_name,
                &[],
            );
            let report = String::from_utf8_lossy(&available.stderr);
            assert!(available.status.success(), "target={target_name}\n{report}");
            let native_unavailable = if target_name != host_target {
                Some("its target does not execute on this host")
            } else if target_name == "macos_arm64" {
                Some("the target has no private filesystem adapter")
            } else {
                None
            };
            let mut expected_available = vec!["passed on Psi interpreter"];
            if let Some(reason) = native_unavailable {
                expected_available.push(reason);
            }
            assert_file_rows_contain(
                &report,
                Some("Checks::file"),
                &expected_available,
                target_name,
            );

            let compared = run_system_private(
                &build_source,
                SYSTEM_PRIVATE_MAIN,
                SYSTEM_PRIVATE_TESTS,
                target_name,
                &["--compare-tests"],
            );
            let compare_report = String::from_utf8_lossy(&compared.stderr);
            if let Some(reason) = native_unavailable {
                assert!(
                    !compared.status.success(),
                    "target={target_name}\n{compare_report}"
                );
                assert_file_rows_contain(
                    &compare_report,
                    Some("Checks::file"),
                    &[
                        "passed on Psi interpreter",
                        reason,
                        "native/Psi comparison unavailable",
                    ],
                    target_name,
                );
            } else {
                let expected_compare: &[&str] = if compared.status.success() {
                    &["passed on Psi interpreter", "native/Psi comparison agrees"]
                } else {
                    &[
                        "passed on Psi interpreter",
                        "native: cannot start the test",
                        "native/Psi comparison unavailable",
                    ]
                };
                assert_file_rows_contain(
                    &compare_report,
                    Some("Checks::file"),
                    expected_compare,
                    target_name,
                );
            }
        }

        // Exercise both Windows hosted targets (`windows_x86_64`, `windows_arm64`).
        // On a matching Windows host, Psi executes `system`'s `Filesystem` against
        // the confined mapped private directory while native reports no private adapter.
        // On non-matching hosts, both engines report their unavailability explicitly
        // after isolated-execution admission checks the Windows bindings.
        // The mapped Windows namespace refuses parent-directory components.
        // A current-directory component still exercises normalization to the exact guest path.
        let windows_tests_source =
            SYSTEM_PRIVATE_TESTS.replace("sub/../sub/./note.txt", "sub/./note.txt");
        for target_name in ["windows_x86_64", "windows_arm64"] {
            let build_source = system_private_build(&system_path, target_name, "");
            let available = run_system_private(
                &build_source,
                SYSTEM_PRIVATE_MAIN,
                &windows_tests_source,
                target_name,
                &[],
            );
            let report = String::from_utf8_lossy(&available.stderr);
            if target_name == host_target {
                assert!(available.status.success(), "target={target_name}\n{report}");
                assert_file_rows_contain(
                    &report,
                    Some("Checks::file"),
                    &[
                        "passed on Psi interpreter",
                        "the target has no private filesystem adapter",
                    ],
                    target_name,
                );
                let compared = run_system_private(
                    &build_source,
                    SYSTEM_PRIVATE_MAIN,
                    &windows_tests_source,
                    target_name,
                    &["--compare-tests"],
                );
                let compare_report = String::from_utf8_lossy(&compared.stderr);
                assert!(
                    !compared.status.success(),
                    "target={target_name}\n{compare_report}"
                );
                assert_file_rows_contain(
                    &compare_report,
                    Some("Checks::file"),
                    &[
                        "passed on Psi interpreter",
                        "the target has no private filesystem adapter",
                        "native/Psi comparison unavailable",
                    ],
                    target_name,
                );
            } else {
                assert!(
                    !available.status.success(),
                    "target={target_name}\n{report}"
                );
                assert_file_rows_contain(
                    &report,
                    Some("Checks::file"),
                    &[
                        "has no runnable engine",
                        "Psi interpreter: the target has no private filesystem adapter",
                        "native: its target does not execute on this host",
                    ],
                    target_name,
                );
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
        let expected_native_reason = if host_target == "macos_arm64" {
            "the target has no private filesystem adapter"
        } else {
            "its target does not execute on this host"
        };
        assert_file_rows_contain(
            &required_report,
            Some("Checks::file"),
            &[
                "passed on Psi interpreter",
                "required by the Build group but unavailable",
                expected_native_reason,
            ],
            "required native macos_arm64",
        );

        // A sibling group without `private_filesystem = true` requesting raw host backing
        // must be rejected before test effects.
        let ungranted_build = system_private_build(
            &system_path,
            host_target,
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
            &ungranted_build,
            &main_with_ungranted,
            &tests_with_ungranted,
            host_target,
            &[],
        );
        assert!(!rejected.status.success());
        let rejected_report = String::from_utf8_lossy(&rejected.stderr);
        let ungranted_row = find_test_row(
            &rejected_report,
            "ungranted_child",
            Some("Checks::ungranted"),
            "ungranted",
        );
        assert!(
            ungranted_row.contains("cannot be produced")
                && ungranted_row.contains("isolated execution"),
            "{ungranted_row}"
        );
    }

    #[test]
    fn delegated_filesystem_provider_compares_native_and_psi_with_child_view_and_app_retention() {
        let host_target = project::host_target_name();
        let kit_build = format!(
            r#"use main.omg as kit;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "delegated_fs_kit" }};
    Build::select_provider::<|kit|::DelegatedFs, |kit|::DefaultFs>(builder, {host_target});
}}
"#
        );
        const KIT_MAIN: &str = r#"public data VirtualFs [copy] {
    created: bool8;
    stored: u8;
}

public boundary trait DelegatedFs {
    machine create_exclusive_and_write(fs: @mutable VirtualFs, byte: u8) -> bool8 reaches none;
    machine read_byte(fs: @VirtualFs) -> u8 reaches none;
}

public DefaultFs satisfies DelegatedFs {
    machine create_exclusive_and_write(fs: @mutable VirtualFs, byte: u8) -> bool8 reaches none {
        let _unused: u8 = byte;
        let _flag: bool8 = fs.created;
        false
    }
    machine read_byte(fs: @VirtualFs) -> u8 reaches none {
        let _flag: bool8 = fs.created;
        11u8
    }
}

public ApplicationFs satisfies DelegatedFs {
    machine create_exclusive_and_write(fs: @mutable VirtualFs, byte: u8) -> bool8 reaches none {
        let _unused: u8 = byte;
        let _flag: bool8 = fs.created;
        false
    }
    machine read_byte(fs: @VirtualFs) -> u8 reaches none {
        let _flag: bool8 = fs.created;
        99u8
    }
}

public TestPrivateFs satisfies DelegatedFs {
    machine create_exclusive_and_write(fs: @mutable VirtualFs, byte: u8) -> bool8 reaches none {
        transition fs.created {
            true -> false,
            false -> create(fs, byte)
        }
        machine create(fs: @mutable VirtualFs, value: u8) -> bool8 {
            fs.created = true;
            fs.stored = value;
            true
        }
    }
    machine read_byte(fs: @VirtualFs) -> u8 reaches none { fs.stored }
}
"#;
        let application_build = format!(
            r#"use main.omg as app;
use {{delegated_fs_kit}}/main.omg as fs_kit;
use {{omega}}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "delegated_fs_app" }};
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: "kit" }}));
    Build::select_provider::<|fs_kit|::DelegatedFs, |fs_kit|::ApplicationFs>(builder, {host_target}, CompositionMode::Fused);
    Build::bind(builder, {host_target}::ProgramEntry, |app|::main);
    let fs_group: TestGroup = builder.tests.group::<|app|::Checks::file>();
    Build::select_provider::<|fs_kit|::DelegatedFs, |fs_kit|::TestPrivateFs>(builder, {host_target}, fs_group);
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
    let created: bool8 = |fs_kit|::DelegatedFs::create_exclusive_and_write(@mutable fs, value);
    let duplicate: bool8 = |fs_kit|::DelegatedFs::create_exclusive_and_write(@mutable fs, 0u8);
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

        let output_directory = TemporaryDirectory::create("omega-delegated-fs-out", false).unwrap();
        let build_output = run_private_filesystem_project(
            "omega-delegated-fs",
            &[
                ("kit/build.omg", &kit_build),
                ("kit/main.omg", KIT_MAIN),
                ("build.omg", &application_build),
                ("main.omg", APP_MAIN),
            ],
            host_target,
            &[
                "--compare-tests",
                "--build-dir",
                output_directory.path().to_str().unwrap(),
            ],
        );
        let stderr = String::from_utf8_lossy(&build_output.stderr);
        assert!(build_output.status.success(), "{stderr}");
        for (test_name, group_name) in [
            ("first_file", "Checks::file"),
            ("second_file", "Checks::file"),
            ("pure_check", "Checks::pure"),
        ] {
            let row = find_test_row(&stderr, test_name, Some(group_name), "delegated fs");
            assert!(
                row.contains("passed on Psi interpreter")
                    && row.contains("native/Psi comparison agrees"),
                "{row}"
            );
        }
        project::assert_executable_exit(
            &output_directory.path().join("delegated_fs_app"),
            0,
            "delegated_fs_app",
        );
    }
}
