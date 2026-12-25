// End-to-end tests verifying that native filesystem adapters preserve counts,
// timestamps, long/surrogate paths, positioned I/O, and directory enumeration
// across Psi and native builds.

#[path = "../../../support/project.rs"]
mod project;
#[path = "../../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::Path;
use std::process::{Command, Output, Stdio};

struct Project(TemporaryDirectory);

impl Project {
    fn new(name: &str) -> Self {
        Self(TemporaryDirectory::create(&format!("filesystem-{name}"), false).unwrap())
    }

    fn write(&self, name: &str, text: &str) {
        let path = self.0.path().join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    fn observe(&self, arguments: &[&str], build: impl AsRef<Path>) -> Output {
        project::observe_command(
            Command::new(env!("CARGO_BIN_EXE_omega"))
                .args(arguments)
                .arg(build.as_ref())
                .current_dir(self.0.path())
                .env(
                    "OMEGA_LIBRARY_ROOT",
                    support::repository_root().join("source/library"),
                )
                .stdin(Stdio::null()),
        )
    }
}

fn report(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn check_program(project: &Project, build: impl AsRef<Path>, psi_work_budget: Option<&str>) {
    for command in ["run", "build"] {
        let mut options = vec![command];
        if command == "run"
            && let Some(budget) = psi_work_budget
        {
            options.extend(["--psi-work-budget", budget]);
        }
        let output = project.observe(&options, &build);
        let text = report(&output);
        assert!(output.status.success(), "{text}");
        assert!(output.stdout.is_empty(), "{output:?}");
    }
}

// @Robustness: We extract declarations by counting `{`/`}` bytes from the
// heading so edits to the real stdlib adapter flow straight into this test;
// unbalanced braces inside string literals or comments would confuse this scan.
fn declaration(source: &str, heading: &str) -> String {
    let start = source.find(heading).unwrap();
    let body = start + source[start..].find('{').unwrap();
    let mut depth = 0;
    for (offset, byte) in source[body..].bytes().enumerate() {
        match byte {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return source[start..=body + offset].to_owned();
                }
            }
            _ => {}
        }
    }
    panic!("unterminated declaration {heading}")
}

// A declaration's file determines which siblings it can call and what its
// import aliases mean. Keep each operation at its standard-library filename.
fn stage_adapter_operations(project: &Project, library: &Path) {
    let files = [
        (
            "filesystem/filesystem.omg",
            &[
                "public data ErrorKind ",
                "public data DirEntry ",
                "public data DirEntryResult ",
            ][..],
        ),
        (
            "filesystem/platforms/windows/filesystem_host.omg",
            &[
                "public data WindowsDirectoryEntry ",
                "public data WindowsDirectoryEntryResult ",
            ][..],
        ),
        (
            "filesystem/platforms/windows/adapter/handles.omg",
            &["machine windows_filesystem_transfer_size("][..],
        ),
        (
            "filesystem/platforms/windows/adapter/metadata.omg",
            &[
                "data WindowsTimestampEncoding ",
                "machine windows_filesystem_encode_timestamp(",
            ][..],
        ),
        (
            "filesystem/platforms/windows/raw/directory_entry.omg",
            &[
                "machine windows_directory_copy_entry(",
                "machine windows_directory_copy_name(",
            ][..],
        ),
        (
            "filesystem/platforms/windows/adapter/directory.omg",
            &[
                "machine windows_filesystem_directory_entry(",
                "data WindowsDirectoryRow ",
                "machine windows_directory_u32(",
                "machine windows_directory_row(",
            ][..],
        ),
    ];
    for (file, headings) in files {
        let source = std::fs::read_to_string(library.join(file)).unwrap();
        let mut staged = String::new();
        for line in source.lines() {
            let Some(import) = line.strip_prefix("use ") else {
                continue;
            };
            let path = import.trim_end_matches(';').split_whitespace().next();
            if files.iter().any(|(name, _)| Some(*name) == path) {
                staged.push_str(line);
                staged.push('\n');
            }
        }
        for heading in headings {
            staged.push_str(&declaration(&source, heading));
            staged.push('\n');
        }
        project.write(file, &staged);
    }
}

fn build() -> String {
    r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
builder.product = BuildProduct::Application { name: "portable_filesystem_values" };
Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#
    .to_owned()
}

#[test]
fn windows_symbolic_links_keep_explicit_kind_for_absent_targets() {
    let project = Project::new("windows-symbolic-links");
    let fixture = support::repository_root().join(
        "source-rust/application/tests/fixtures/filesystem/run/windows_symbolic_link/build.omg",
    );
    for target in ["windows_x86_64", "windows_arm64"] {
        let out = project.0.path().join(target);
        let built = Command::new(env!("CARGO_BIN_EXE_omega"))
            .current_dir(project.0.path())
            .env(
                "OMEGA_LIBRARY_ROOT",
                support::repository_root().join("source/library"),
            )
            .args(["build", "--target", target, "--build-dir"])
            .arg(out)
            .arg(&fixture)
            .stdin(Stdio::null())
            .output()
            .unwrap();
        assert!(built.status.success(), "{}", report(&built));
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::{FileTypeExt, symlink_file};
        let root = project.0.path();
        let supported = match symlink_file("missing", root.join("control")) {
            Ok(()) => true,
            Err(error) if error.raw_os_error() == Some(1314) => false,
            Err(error) => panic!("checking native symlink support: {error}"),
        };
        let target = if cfg!(target_arch = "aarch64") {
            "windows_arm64"
        } else {
            "windows_x86_64"
        };
        let run = project::observe_command(
            Command::new(root.join(target).join("omega-program.exe"))
                .current_dir(root)
                .stdin(Stdio::null()),
        );
        assert!(run.status.success(), "{}", report(&run));
        for (name, expected, directory) in [
            ("link-file", "missing-f-é", false),
            ("link-directory", "missing-d", true),
        ] {
            let path = root.join(name);
            let metadata = std::fs::symlink_metadata(&path);
            if supported {
                let kind = metadata.unwrap().file_type();
                assert!(if directory {
                    kind.is_symlink_dir()
                } else {
                    kind.is_symlink_file()
                });
                assert_eq!(std::fs::read_link(path).unwrap(), Path::new(expected));
            } else {
                assert_eq!(metadata.unwrap_err().kind(), std::io::ErrorKind::NotFound);
            }
        }
    }
}

#[test]
fn raw_windows_filesystem_methods_publish_the_shared_path_domain() {
    let project = Project::new("windows-path-signatures");
    let library = support::repository_root().join("source/library/system");
    for file in [
        "filesystem/filesystem_host.omg",
        "filesystem/platforms/windows/filesystem_host.omg",
    ] {
        project.write(file, &std::fs::read_to_string(library.join(file)).unwrap());
    }
    project.write("main.omg", "");
    project.write(
        "build.omg",
        r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "raw_fs" }; }"#,
    );
    let output = project.observe(&["--check"], "main.omg");
    assert!(output.status.success(), "{}", report(&output));
}

#[test]
fn windows_adapter_values_preserve_counts_timestamps_and_whole_names() {
    let project = Project::new("values");
    let library = support::repository_root().join("source/library/system");
    let main = include_str!("../../../fixtures/filesystem/run/windows_adapter_values/main.omg");
    project.write("main.omg", main);
    stage_adapter_operations(&project, &library);
    project.write("build.omg", &build());
    check_program(&project, "build.omg", None);

    // Only the requested extent changes: the same copy must refuse byte 766.
    let invalid = main.replacen(
        "windows_directory_copy_entry(@source, 765, 16)",
        "windows_directory_copy_entry(@source, 766, 16)",
        1,
    );
    assert_ne!(invalid, main);
    project.write("main.omg", &invalid);
    let output = project.observe(&["--check"], "build.omg");
    let text = report(&output);
    assert!(!output.status.success(), "{text}");
    assert!(
        text.contains("windows_directory_copy_entry") && text.contains("766 <= 765"),
        "{text}"
    );
}

#[test]
fn windows_directory_names_retain_unsigned_counts_and_the_first_error() {
    let project = Project::new("windows-directory-names");
    let system_library = support::repository_root().join("source/library/system");
    let library = system_library.join("filesystem/platforms/windows/raw");
    let host = std::fs::read_to_string(
        system_library.join("filesystem/platforms/windows/filesystem_host.omg"),
    )
    .unwrap();
    project.write(
        "filesystem/platforms/windows/filesystem_host.omg",
        &declaration(&host, "public data WindowsDirectoryCountResult "),
    );
    project.write(
        "filesystem/filesystem_host.omg",
        &std::fs::read_to_string(system_library.join("filesystem/filesystem_host.omg")).unwrap(),
    );
    project.write(
        "private_handle.omg",
        "domain i64::WindowsPrivateNonalertFileOrAbsent requires self != -1;",
    );
    project.write(
        "control.omg",
        "public machine windows_filesystem_native_close_handle(handle: u64) -> i32 { -6 }\n\
         public machine windows_filesystem_native_last_error() -> u32 { 6 }",
    );
    let records = std::fs::read_to_string(library.join("directory_native.omg")).unwrap();
    project.write(
        "native_record.omg",
        &declaration(&records, "data WindowsNativeDirectoryNameInfo "),
    );
    let scan = std::fs::read_to_string(library.join("directory.omg")).unwrap();
    let mut program =
        include_str!("../../../fixtures/filesystem/run/windows_directory_names/main.omg")
            .to_owned();
    for heading in [
        "data WindowsDirectoryStep ",
        "machine windows_directory_error(",
        "machine windows_directory_dot(",
        "machine windows_directory_scan_names(",
        "machine windows_directory_count_names(",
    ] {
        program.push_str(&declaration(&scan, heading));
        program.push('\n');
    }
    project.write("main.omg", &program);
    project.write("build.omg", &build());
    check_program(&project, "build.omg", None);
}

#[test]
fn windows_canonicalize_preserves_a_long_resolved_path_and_short_buffers() {
    let project = Project::new("windows-long-path");
    project.write(
        "native.omg",
        include_str!("../../../fixtures/filesystem/run/windows_long_canonical/native.omg"),
    );
    let system_library = support::repository_root().join("source/library/system");
    project.write(
        "utf16.omg",
        &std::fs::read_to_string(system_library.join("text/platforms/windows/utf16.omg")).unwrap(),
    );
    let query = std::fs::read_to_string(
        system_library.join("filesystem/platforms/windows/raw/path_query.omg"),
    )
    .unwrap();
    let mut program =
        include_str!("../../../fixtures/filesystem/run/windows_long_canonical/main.omg").to_owned();
    for heading in [
        "machine windows_canonical_query(",
        "machine windows_canonical_query_large(",
        "machine windows_encode_canonical_direct(",
    ] {
        program.push_str(&declaration(&query, heading));
        program.push('\n');
    }
    project.write("main.omg", &program);
    project.write("build.omg", &build());
    check_program(&project, "build.omg", None);
}

#[test]
fn windows_input_paths_preserve_a_surrogate_pair_at_the_native_limit() {
    let project = Project::new("windows-input-path");
    let library = support::repository_root().join("source/library/system/text/platforms/windows");
    project.write(
        "utf8.omg",
        &std::fs::read_to_string(library.join("utf8.omg")).unwrap(),
    );
    project.write(
        "main.omg",
        include_str!("../../../fixtures/filesystem/run/windows_input_path/main.omg"),
    );
    project.write("build.omg", &build());
    check_program(&project, "build.omg", Some("80000000"));
}

#[test]
fn portable_filesystem_public_calls_preserve_neighboring_bytes() {
    // The fixture's own Build declares its standard-library edge. The program
    // runs in a scratch directory, where it creates and removes its files.
    let build = support::repository_root()
        .join("source-rust/application/tests/fixtures/filesystem/run/public_values/build.omg");
    let project = Project::new("public");
    check_program(&project, &build, None);
}

#[test]
fn positioned_io_preserves_the_lock_cursor_and_original_access() {
    let build = support::repository_root()
        .join("source-rust/application/tests/fixtures/filesystem/run/locked_position/build.omg");
    let project = Project::new("locked-position");
    check_program(&project, &build, None);
}

// This rule checks POSIX mode bits and consumes its input directory.
#[cfg(unix)]
#[test]
fn portable_filesystem_rules_hold_when_interpreted_and_built() {
    let build = support::repository_root()
        .join("source-rust/application/tests/fixtures/filesystem/run/portable_rules/build.omg");
    for command in ["run", "build"] {
        let project = Project::new(command);
        let wide = project.0.path().join("omega_fs_rules_wide");
        std::fs::create_dir(&wide).unwrap();
        for index in 0..4200 {
            std::fs::File::create(wide.join(index.to_string())).unwrap();
        }

        let output = project.observe(&[command], &build);
        let text = report(&output);
        assert_eq!(output.status.code(), Some(42), "{command}: {text}");
        for tree in [wide, project.0.path().join("omega_fs_rules")] {
            assert!(
                !tree.try_exists().unwrap(),
                "{command} left {}",
                tree.display()
            );
        }
    }
}

#[test]
fn posix_enumeration_filters_real_names_within_each_returned_batch() {
    let project = Project::new("posix-directory-names");
    let library = support::repository_root().join("source/library/system");
    for file in [
        "filesystem/filesystem_host.omg",
        "filesystem/platforms/posix/directory_records.omg",
    ] {
        project.write(file, &std::fs::read_to_string(library.join(file)).unwrap());
    }
    let filesystem = std::fs::read_to_string(library.join("filesystem/filesystem.omg")).unwrap();
    let mut results = String::new();
    for name in [
        "ErrorKind ",
        "IoResult ",
        "EmptyResult ",
        "DirEntry [",
        "DirEntryResult ",
        "OpenOptions ",
    ] {
        results.push_str(&declaration(&filesystem, &format!("public data {name}")));
        results.push('\n');
    }
    project.write("filesystem/filesystem.omg", &results);
    project.write(
        "filesystem/platforms/posix/filesystem_host.omg",
        include_str!("../../../fixtures/filesystem/run/posix_directory_names/raw.omg"),
    );
    project.write(
        "main.omg",
        include_str!("../../../fixtures/filesystem/run/posix_directory_names/main.omg"),
    );

    let source =
        std::fs::read_to_string(library.join("filesystem/platforms/posix/filesystem_adapter.omg"))
            .unwrap();
    let mut adapter = source
        .lines()
        .take_while(|line| line.starts_with("use "))
        .collect::<Vec<_>>()
        .join("\n");
    adapter.push('\n');
    for heading in [
        "data PosixFilesystem\n",
        "data PosixDirectoryKind ",
        "data PosixDirectoryItem ",
        "machine posix_filesystem_directory_record(",
        "machine posix_filesystem_start_directory(",
        "machine posix_filesystem_next_child(",
        "machine posix_filesystem_scan_names(",
        "machine posix_filesystem_read_dir_count(",
        "machine posix_filesystem_read_dir_is_empty(",
        "machine posix_filesystem_read_dir_nth(",
        "machine posix_filesystem_read_dir_entry_fd(",
        "machine posix_filesystem_select_child(",
    ] {
        adapter.push_str(&declaration(&source, heading));
        adapter.push('\n');
    }
    // Both injected host errors are EACCES. Error translation is exercised
    // separately in the target-provider tests.
    adapter.push_str(r#"
machine posix_filesystem_error_i32(result: i32) -> |filesystem|::ErrorKind { |filesystem|::ErrorKind::PermissionDenied }
machine posix_filesystem_error_i64(result: i64) -> |filesystem|::ErrorKind { |filesystem|::ErrorKind::PermissionDenied }
"#);
    project.write("posix_filesystem_adapter.omg", &adapter);
    let mut settings = String::from(
        "use main.omg as app;\nuse filesystem/platforms/posix/filesystem_host.omg as posix_host;\nmachine build(b: @mutable BuildPlan) { b.product = BuildProduct::Application { name: \"posix_names\" };\n",
    );
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "macos_x86_64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        settings.push_str(&format!("Build::select_provider::<|posix_host|::PosixFilesystemHost, |posix_host|::Stream>(b, {target});\nBuild::select_provider::<|posix_host|::PosixFilesystemTarget, |posix_host|::Geometry>(b, {target});\nBuild::bind(b, {target}::ProgramEntry, |app|::main);\n"));
    }
    settings.push('}');
    project.write("build.omg", &settings);
    check_program(&project, "build.omg", None);
}
