//! Deterministic Axis 21 end-to-end torture suite for:
//! - 2-, 3-, and 4-byte UTF-8 string literals (emoji, CJK, combining marks) and all valid
//!   escape sequences (`\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\xNN`) across LF and CRLF files,
//!   verified identically under `omega run`, native `omega build`, and `omega source format`.
//! - UTF-8 BOM, rejected `\u{...}` escapes, and invalid UTF-8 byte sequence rejection across
//!   `omega run`, `omega build`, `omega source format`, and `omega source parse` without panics.
//! - OS path extremes (spaces, dots, Unicode directory names, deep relative `../` paths,
//!   forward `/` vs native separators, and Windows `\\?\` extended-length paths) across
//!   `omega run`, `omega build`, `omega source format`, and `omega packages`.

#[path = "../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::process::Output;
#[cfg(windows)]
use std::{
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

const APP_BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "utf8_paths_app" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let system_reach: [BoundaryServiceReference; 2] = [
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, system, @system_reach[..]);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
}
"#;

const UTF8_ESCAPES_MAIN: &str = r#"use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;
use {system}/console/console.omg;

// Line comment with 2-, 3-, and 4-byte UTF-8: café 漢字 é 😀🚀
/* Nested /* block comment: 日本語 🦀 */ */
public machine main()
blocks?
reaches |process_authority|::StandardOutput + |process_exit|::ProcessExit
terminates? {
    let utf8_2: @[u8] = "café_Ω_Я";
    let utf8_3: @[u8] = "漢字_日本語_€";
    let combining_nfd: @[u8] = "é";
    let precomposed_nfc: @[u8] = "é";
    let utf8_4: @[u8] = "😀🦀🚀𝄞";
    let escapes: @[u8] = "\n\r\t\0\\\"\x00\x7f\x80\xff\x4A\x4a";
    |console|::Console::write(utf8_2);
    |console|::Console::write("|");
    |console|::Console::write(utf8_3);
    |console|::Console::write("|");
    |console|::Console::write(combining_nfd);
    |console|::Console::write("|");
    |console|::Console::write(precomposed_nfc);
    |console|::Console::write("|");
    |console|::Console::write(utf8_4);
    |console|::Console::write("|");
    |console|::Console::write(escapes);
    |process_exit|::ProcessExit::exit_process(0);
}
"#;

const SIMPLE_MAIN: &str = r#"use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;
use {system}/console/console.omg;

// Path torture marker: café 日本語 🚀
public machine main()
blocks?
reaches |process_authority|::StandardOutput + |process_exit|::ProcessExit
terminates? {
    |console|::Console::write("ok:café:日本語:😀");
    |process_exit|::ProcessExit::exit_process(0);
}
"#;

const PKG_BUILD: &str = r#"machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "utf8_path_pkg" };
}
"#;

const PKG_MAIN: &str = r#"// Package with UTF-8 comment: café 漢字 😀
public machine answer() -> u64 {
    42
}
"#;

fn expected_utf8_escapes_stdout() -> Vec<u8> {
    let mut expected = Vec::new();
    expected.extend_from_slice("café_Ω_Я".as_bytes());
    expected.push(b'|');
    expected.extend_from_slice("漢字_日本語_€".as_bytes());
    expected.push(b'|');
    // Confirm the combining literal in UTF8_ESCAPES_MAIN is genuinely NFD (3 bytes: 'e' + U+0301).
    let decomposed_name = "e\u{0301}";
    assert_eq!(decomposed_name.len(), 3);
    expected.extend_from_slice(decomposed_name.as_bytes());
    expected.push(b'|');
    expected.extend_from_slice("é".as_bytes());
    expected.push(b'|');
    expected.extend_from_slice("😀🦀🚀𝄞".as_bytes());
    expected.push(b'|');
    expected.extend_from_slice(b"\n\r\t\0\\\"\x00\x7f\x80\xffJJ");
    expected
}

#[cfg(windows)]
fn run_omega_os(directory: &Path, arguments: &[std::ffi::OsString]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_omega"))
        .args(arguments)
        .current_dir(directory)
        .stdin(Stdio::null())
        .output()
        .expect("omega process launches")
}

fn assert_no_panic(output: &Output, label: &str) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        !stderr.contains("panicked at") && !stdout.contains("panicked at"),
        "{label}: omega panicked!\nstatus: {:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
        output.status
    );
}

#[test]
fn utf8_literals_escapes_and_crlf_vs_lf_execute_and_format_identically() {
    let expected = expected_utf8_escapes_stdout();
    let lf_main = UTF8_ESCAPES_MAIN;
    assert!(
        lf_main
            .as_bytes()
            .windows(3)
            .any(|byte_window| byte_window == b"e\xcc\x81"),
        "test fixture must contain NFD e+combining-acute bytes"
    );
    let crlf_main = lf_main.replace('\n', "\r\n");
    let crlf_build = APP_BUILD.replace('\n', "\r\n");

    for (label, build_source, main_source) in [
        ("lf", APP_BUILD, lf_main),
        ("crlf", crlf_build.as_str(), crlf_main.as_str()),
    ] {
        let scratch = project::stage(
            &format!("axis21-utf8-{label}"),
            &[("build.omg", build_source), ("main.omg", main_source)],
        );
        let root = scratch.path();

        // 1. `omega run build.omg`
        let ran = project::omega(root, &["run", "build.omg"]);
        assert_no_panic(&ran, &format!("omega run ({label})"));
        assert!(
            ran.status.success(),
            "omega run ({label}) failed:\n{}",
            String::from_utf8_lossy(&ran.stderr)
        );
        assert_eq!(
            ran.stdout, expected,
            "omega run ({label}) stdout byte mismatch"
        );

        // 2. Native `omega build` + execute
        let built = project::build_and_run(root, &["build.omg"]);
        assert_no_panic(&built, &format!("omega build ({label})"));
        assert!(
            built.status.success(),
            "omega build ({label}) failed:\nstdout: {:?}\nstderr: {}",
            built.stdout,
            String::from_utf8_lossy(&built.stderr)
        );
        assert_eq!(
            built.stdout, expected,
            "native built binary ({label}) stdout byte mismatch"
        );

        // 3. `omega source format` + idempotent `--check`
        let format_apply = project::omega(root, &["source", "format", "main.omg", "build.omg"]);
        assert_no_panic(&format_apply, &format!("omega source format ({label})"));
        assert!(
            format_apply.status.success(),
            "omega source format ({label}) failed:\n{}",
            String::from_utf8_lossy(&format_apply.stderr)
        );
        let format_check = project::omega(
            root,
            &["source", "format", "--check", "main.omg", "build.omg"],
        );
        assert_no_panic(
            &format_check,
            &format!("omega source format --check ({label})"),
        );
        assert!(
            format_check.status.success(),
            "omega source format --check ({label}) not idempotent:\n{}",
            String::from_utf8_lossy(&format_check.stderr)
        );

        // 4. Re-run after formatting to prove formatting preserved every UTF-8 and escape byte.
        let ran_after_format = project::omega(root, &["run", "build.omg"]);
        assert_no_panic(
            &ran_after_format,
            &format!("omega run post-format ({label})"),
        );
        assert!(
            ran_after_format.status.success(),
            "omega run post-format ({label}) failed:\n{}",
            String::from_utf8_lossy(&ran_after_format.stderr)
        );
        assert_eq!(
            ran_after_format.stdout, expected,
            "omega run post-format ({label}) stdout byte mismatch"
        );
    }

    // 5. Formatting LF vs CRLF versions of the exact same source (including `//` line comments
    //    with UTF-8) must produce identical canonical LF output with zero stray `\r` bytes.
    let lf_directory = project::stage("axis21-fmt-lf", &[("main.omg", lf_main)]);
    let crlf_directory = project::stage("axis21-fmt-crlf", &[("main.omg", crlf_main.as_str())]);
    let format_lf = project::omega(lf_directory.path(), &["source", "format", "main.omg"]);
    let format_crlf = project::omega(crlf_directory.path(), &["source", "format", "main.omg"]);
    assert!(
        format_lf.status.success(),
        "LF format failed:\n{}",
        String::from_utf8_lossy(&format_lf.stderr)
    );
    assert!(
        format_crlf.status.success(),
        "CRLF format failed:\n{}",
        String::from_utf8_lossy(&format_crlf.stderr)
    );
    let formatted_lf = std::fs::read(lf_directory.path().join("main.omg")).unwrap();
    let formatted_crlf = std::fs::read(crlf_directory.path().join("main.omg")).unwrap();
    assert!(
        !formatted_crlf.contains(&b'\r'),
        "CRLF-formatted output still contains stray CR bytes: {:?}",
        String::from_utf8_lossy(&formatted_crlf)
    );
    assert_eq!(
        formatted_crlf, formatted_lf,
        "formatting CRLF source diverged from formatting identical LF source"
    );
}

#[test]
fn bom_invalid_utf8_and_rejected_unicode_escapes_fail_cleanly_without_panics() {
    let scratch = TemporaryDirectory::create("axis21-invalid-utf8", false).unwrap();

    // Per `00_source-files-to-tokens`, a single initial UTF-8 BOM is accepted trivia
    // while double or non-initial BOMs are rejected outside the lexical profile.
    let single_bom_directory = scratch.path().join("single_utf8_bom");
    std::fs::create_dir_all(&single_bom_directory).unwrap();
    std::fs::write(single_bom_directory.join("build.omg"), APP_BUILD).unwrap();
    std::fs::write(
        single_bom_directory.join("main.omg"),
        [b"\xef\xbb\xbf".as_slice(), b"public machine main() {}\n"].concat(),
    )
    .unwrap();
    for (command_label, arguments) in [
        ("source parse", vec!["source", "parse", "main.omg"]),
        ("run", vec!["run", "build.omg"]),
        ("build", vec!["build", "--build-dir", "out", "build.omg"]),
    ] {
        let output = project::omega(&single_bom_directory, &arguments);
        assert_no_panic(&output, &format!("single_utf8_bom / {command_label}"));
        assert!(
            output.status.success(),
            "single_utf8_bom / {command_label} unexpectedly failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let format_check = project::omega(
        &single_bom_directory,
        &["source", "format", "--check", "main.omg"],
    );
    assert_no_panic(&format_check, "single_utf8_bom / source format --check");
    assert_eq!(
        format_check.status.code(),
        Some(1),
        "single_utf8_bom / source format --check should report formatting needed (BOM stripped):\n{}",
        String::from_utf8_lossy(&format_check.stderr)
    );
    assert!(
        String::from_utf8_lossy(&format_check.stderr).contains("needs formatting:"),
        "single_utf8_bom / source format --check reported unexpected error:\n{}",
        String::from_utf8_lossy(&format_check.stderr)
    );

    let invalid_cases: &[(&str, Vec<u8>)] = &[
        (
            "double_utf8_bom",
            [
                b"\xef\xbb\xbf\xef\xbb\xbf".as_slice(),
                b"public machine main() {}\n",
            ]
            .concat(),
        ),
        (
            "non_initial_utf8_bom",
            [b" \xef\xbb\xbf".as_slice(), b"public machine main() {}\n"].concat(),
        ),
        (
            "lone_continuation_byte",
            b"public machine main() { let x = 1; }\n\x80\n".to_vec(),
        ),
        (
            "truncated_2byte_utf8",
            b"// comment \xc2\npublic machine main() {}\n".to_vec(),
        ),
        (
            "truncated_3byte_utf8",
            b"public machine main() { let s: @[u8] = \"\xe2\x82\"; }\n".to_vec(),
        ),
        (
            "truncated_4byte_utf8",
            b"public machine main() { let s: @[u8] = \"\xf0\x9f\x98\"; }\n".to_vec(),
        ),
        (
            "overlong_slash",
            b"// \xc0\xaf\npublic machine main() {}\n".to_vec(),
        ),
        (
            "utf16_surrogate_half",
            b"// \xed\xa0\x80\npublic machine main() {}\n".to_vec(),
        ),
        (
            "above_u10ffff",
            b"// \xf4\x90\x80\x80\npublic machine main() {}\n".to_vec(),
        ),
        (
            "raw_0xff_in_string",
            b"public machine main() { let s: @[u8] = \"hi\xff\"; }\n".to_vec(),
        ),
        (
            "unicode_codepoint_escape",
            b"public machine main() {\n    let s: @[u8] = \"\\u{1f600}\";\n}\n".to_vec(),
        ),
    ];

    for (name, bytes) in invalid_cases {
        let case_directory = scratch.path().join(name);
        std::fs::create_dir_all(&case_directory).unwrap();
        std::fs::write(case_directory.join("build.omg"), APP_BUILD).unwrap();
        std::fs::write(case_directory.join("main.omg"), bytes).unwrap();

        for (command_label, arguments) in [
            ("source parse", vec!["source", "parse", "main.omg"]),
            (
                "source format --check",
                vec!["source", "format", "--check", "main.omg"],
            ),
            ("run", vec!["run", "build.omg"]),
            ("build", vec!["build", "--build-dir", "out", "build.omg"]),
        ] {
            let output = project::omega(&case_directory, &arguments);
            assert_no_panic(&output, &format!("{name} / {command_label}"));
            assert!(
                !output.status.success(),
                "{name} / {command_label} unexpectedly succeeded"
            );
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(
                !stderr.trim().is_empty(),
                "{name} / {command_label} failed with empty stderr"
            );
        }
    }
}

#[test]
fn extreme_paths_spaces_dots_unicode_deep_relative_and_separators_work_across_cli() {
    let scratch = TemporaryDirectory::create("axis21-paths", false).unwrap();
    let root = scratch.path();

    let project_directories = [
        ("spaces", root.join("my omega project").join("sub dir")),
        (
            "dots",
            root.join("v1.2.3.beta").join(".hidden.dir").join("a..b"),
        ),
        ("unicode", root.join("проект_日本語_café_🚀")),
        (
            "combined",
            root.join("dir with spaces")
                .join("v2.0.dot")
                .join("日本語 café 🚀"),
        ),
    ];

    let host_target = if cfg!(target_os = "windows") {
        if cfg!(target_arch = "aarch64") {
            "windows_arm64"
        } else {
            "windows_x86_64"
        }
    } else if cfg!(target_os = "macos") {
        if cfg!(target_arch = "aarch64") {
            "macos_arm64"
        } else {
            "macos_x86_64"
        }
    } else if cfg!(target_arch = "aarch64") {
        "linux_arm64"
    } else {
        "linux_x86_64"
    };

    for (label, directory) in &project_directories {
        let application_directory = directory.join("app");
        let package_directory = directory.join("pkg");
        std::fs::create_dir_all(&application_directory).unwrap();
        std::fs::create_dir_all(&package_directory).unwrap();

        std::fs::write(application_directory.join("build.omg"), APP_BUILD).unwrap();
        std::fs::write(application_directory.join("main.omg"), SIMPLE_MAIN).unwrap();
        std::fs::write(package_directory.join("build.omg"), PKG_BUILD).unwrap();
        std::fs::write(package_directory.join("main.omg"), PKG_MAIN).unwrap();

        // 1. `omega source format` on directory and explicit file path
        let format_output = project::omega(
            &application_directory,
            &["source", "format", "--check", "main.omg"],
        );
        assert_no_panic(&format_output, &format!("{label}: source format"));
        let format_apply =
            project::omega(&application_directory, &["source", "format", "main.omg"]);
        assert_no_panic(&format_apply, &format!("{label}: source format apply"));
        assert!(
            format_apply.status.success(),
            "{label}: source format apply failed:\n{}",
            String::from_utf8_lossy(&format_apply.stderr)
        );

        // 2. `omega run`
        let ran = project::omega(&application_directory, &["run", "build.omg"]);
        assert_no_panic(&ran, &format!("{label}: omega run"));
        assert!(
            ran.status.success(),
            "{label}: omega run failed:\n{}",
            String::from_utf8_lossy(&ran.stderr)
        );
        assert_eq!(ran.stdout, "ok:café:日本語:😀".as_bytes());

        // 3. `omega build` into an extreme `--build-dir` with spaces + dots + Unicode
        let output_directory = directory.join("build out.v1 日本語");
        let built = project::omega(
            &application_directory,
            &[
                "build",
                "--build-dir",
                output_directory.to_str().unwrap(),
                "build.omg",
            ],
        );
        assert_no_panic(&built, &format!("{label}: omega build"));
        assert!(
            built.status.success(),
            "{label}: omega build failed:\n{}",
            String::from_utf8_lossy(&built.stderr)
        );

        // 4. `omega packages update --offline`
        let package_output = project::omega(
            &package_directory,
            &["packages", "update", "--offline", "--target", host_target],
        );
        assert_no_panic(&package_output, &format!("{label}: omega packages update"));
        assert!(
            package_output.status.success(),
            "{label}: omega packages update failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&package_output.stdout),
            String::from_utf8_lossy(&package_output.stderr)
        );
    }

    // 5. Deep relative `../` paths with forward `/` separators from a sibling nested working dir.
    let deep_cwd = root.join("nested").join("a").join("b").join("c").join("d");
    std::fs::create_dir_all(&deep_cwd).unwrap();
    let relative_application_build =
        "../../../../../dir with spaces/v2.0.dot/日本語 café 🚀/app/build.omg";
    let relative_application_main =
        "../../../../../dir with spaces/v2.0.dot/日本語 café 🚀/app/main.omg";
    let relative_build_directory = "../../../../../dir with spaces/v2.0.dot/日本語 café 🚀/rel_out";

    let relative_format = project::omega(
        &deep_cwd,
        &["source", "format", "--check", relative_application_main],
    );
    assert_no_panic(&relative_format, "deep relative source format");
    assert!(
        relative_format.status.success(),
        "deep relative source format failed:\n{}",
        String::from_utf8_lossy(&relative_format.stderr)
    );

    let relative_run = project::omega(&deep_cwd, &["run", relative_application_build]);
    assert_no_panic(&relative_run, "deep relative omega run");
    assert!(
        relative_run.status.success(),
        "deep relative omega run failed:\n{}",
        String::from_utf8_lossy(&relative_run.stderr)
    );
    assert_eq!(relative_run.stdout, "ok:café:日本語:😀".as_bytes());

    let relative_build = project::omega(
        &deep_cwd,
        &[
            "build",
            "--build-dir",
            relative_build_directory,
            relative_application_build,
        ],
    );
    assert_no_panic(&relative_build, "deep relative omega build");
    assert!(
        relative_build.status.success(),
        "deep relative omega build failed:\n{}",
        String::from_utf8_lossy(&relative_build.stderr)
    );

    // 6. Diagnostic span accuracy on a deliberate lex error after multi-byte UTF-8
    //    inside an extreme Unicode/space path: scalar column must match across CLI commands.
    let error_directory = root.join("err dir.1").join("café_😀");
    std::fs::create_dir_all(&error_directory).unwrap();
    std::fs::write(error_directory.join("build.omg"), APP_BUILD).unwrap();
    std::fs::write(
        error_directory.join("main.omg"),
        "// line 1 café\npublic machine main() {\n    let s: @[u8] = \"😀\\u{1f600}\";\n}\n",
    )
    .unwrap();
    // Line 3: `    let s: @[u8] = "😀\u{1f600}";`
    // 1-based Unicode scalar column of `\u` is 22 (20 ASCII chars + 1 emoji `😀` = 21 scalars before `\`).
    for (command_label, arguments) in [
        ("run", vec!["run", "build.omg"]),
        ("source parse", vec!["source", "parse", "main.omg"]),
        (
            "source format --check",
            vec!["source", "format", "--check", "main.omg"],
        ),
    ] {
        let error_output = project::omega(&error_directory, &arguments);
        assert_no_panic(
            &error_output,
            &format!("extreme path error diagnostic ({command_label})"),
        );
        assert!(!error_output.status.success());
        let stderr = String::from_utf8_lossy(&error_output.stderr);
        assert!(
            stderr.contains(":3:22:"),
            "{command_label}: expected Unicode scalar position :3:22: in diagnostic, got:\n{stderr}"
        );
    }

    // 7. `omega packages update` and `omega packages audit` using `--project` with deep relative `../`.
    let relative_package_directory = "../../../../../dir with spaces/v2.0.dot/日本語 café 🚀/pkg";
    let relative_package_update = project::omega(
        &deep_cwd,
        &[
            "packages",
            "update",
            "--offline",
            "--project",
            relative_package_directory,
            "--target",
            host_target,
        ],
    );
    assert_no_panic(
        &relative_package_update,
        "deep relative omega packages update --project",
    );
    assert!(
        relative_package_update.status.success(),
        "deep relative omega packages update --project failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&relative_package_update.stdout),
        String::from_utf8_lossy(&relative_package_update.stderr)
    );

    let relative_package_audit = project::omega(
        &deep_cwd,
        &[
            "packages",
            "audit",
            "--project",
            relative_package_directory,
            "--target",
            host_target,
        ],
    );
    assert_no_panic(
        &relative_package_audit,
        "deep relative omega packages audit --project",
    );
    assert!(
        relative_package_audit.status.success(),
        "deep relative omega packages audit --project failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&relative_package_audit.stdout),
        String::from_utf8_lossy(&relative_package_audit.stderr)
    );
}

#[cfg(windows)]
#[test]
fn windows_extended_length_verbatim_and_forward_slash_paths_work_across_cli() {
    let scratch = TemporaryDirectory::create("axis21-win-verbatim", false).unwrap();
    let base = scratch
        .path()
        .join("win spaces")
        .join("v1.0.dot")
        .join("日本語_café");
    let application_directory = base.join("app");
    let package_directory = base.join("pkg");
    std::fs::create_dir_all(&application_directory).unwrap();
    std::fs::create_dir_all(&package_directory).unwrap();

    std::fs::write(application_directory.join("build.omg"), APP_BUILD).unwrap();
    std::fs::write(application_directory.join("main.omg"), SIMPLE_MAIN).unwrap();
    std::fs::write(package_directory.join("build.omg"), PKG_BUILD).unwrap();
    std::fs::write(package_directory.join("main.omg"), PKG_MAIN).unwrap();

    // `fs::canonicalize` on Windows produces a `\\?\C:\...` verbatim extended-length path.
    let verbatim_application_build: PathBuf =
        std::fs::canonicalize(application_directory.join("build.omg")).unwrap();
    let verbatim_application_main: PathBuf =
        std::fs::canonicalize(application_directory.join("main.omg")).unwrap();
    let verbatim_base: PathBuf = std::fs::canonicalize(&base).unwrap();
    let verbatim_output_directory = verbatim_base.join("verbatim_out");
    let verbatim_package_directory: PathBuf = std::fs::canonicalize(&package_directory).unwrap();

    assert!(
        verbatim_application_build
            .to_string_lossy()
            .starts_with(r"\\?\"),
        "expected Windows verbatim path, got {}",
        verbatim_application_build.display()
    );

    // 1. `omega source format` with `\\?\` path
    let format_output = run_omega_os(
        scratch.path(),
        &[
            "source".into(),
            "format".into(),
            verbatim_application_main.as_os_str().to_os_string(),
        ],
    );
    assert_no_panic(&format_output, "windows verbatim source format");
    assert!(
        format_output.status.success(),
        "windows verbatim source format failed:\n{}",
        String::from_utf8_lossy(&format_output.stderr)
    );

    // 2. `omega run` with `\\?\` path
    let ran = run_omega_os(
        scratch.path(),
        &[
            "run".into(),
            verbatim_application_build.as_os_str().to_os_string(),
        ],
    );
    assert_no_panic(&ran, "windows verbatim omega run");
    assert!(
        ran.status.success(),
        "windows verbatim omega run failed:\n{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    assert_eq!(ran.stdout, "ok:café:日本語:😀".as_bytes());

    // 3. `omega build` with `\\?\` build-dir and `\\?\` build.omg
    let built = run_omega_os(
        scratch.path(),
        &[
            "build".into(),
            "--build-dir".into(),
            verbatim_output_directory.as_os_str().to_os_string(),
            verbatim_application_build.as_os_str().to_os_string(),
        ],
    );
    assert_no_panic(&built, "windows verbatim omega build");
    assert!(
        built.status.success(),
        "windows verbatim omega build failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );

    // 4. `omega packages update --offline --project \\?\...` and `omega packages audit --project \\?\...`
    let host_target = if cfg!(target_arch = "aarch64") {
        "windows_arm64"
    } else {
        "windows_x86_64"
    };
    let package_output = run_omega_os(
        scratch.path(),
        &[
            "packages".into(),
            "update".into(),
            "--offline".into(),
            "--project".into(),
            verbatim_package_directory.as_os_str().to_os_string(),
            "--target".into(),
            host_target.into(),
        ],
    );
    assert_no_panic(
        &package_output,
        "windows verbatim omega packages update --project",
    );
    assert!(
        package_output.status.success(),
        "windows verbatim omega packages update --project failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&package_output.stdout),
        String::from_utf8_lossy(&package_output.stderr)
    );

    let package_audit = run_omega_os(
        scratch.path(),
        &[
            "packages".into(),
            "audit".into(),
            "--project".into(),
            verbatim_package_directory.as_os_str().to_os_string(),
            "--target".into(),
            host_target.into(),
        ],
    );
    assert_no_panic(
        &package_audit,
        "windows verbatim omega packages audit --project",
    );
    assert!(
        package_audit.status.success(),
        "windows verbatim omega packages audit --project failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&package_audit.stdout),
        String::from_utf8_lossy(&package_audit.stderr)
    );

    // 5. Execute the natively built executable from inside the `\\?\` build-dir.
    let built_executable = verbatim_output_directory.join("utf8_paths_app.exe");
    let executable_output = Command::new(&built_executable)
        .current_dir(&application_directory)
        .stdin(Stdio::null())
        .output()
        .expect("built executable runs from verbatim path");
    assert!(
        executable_output.status.success(),
        "built executable failed:\n{}",
        String::from_utf8_lossy(&executable_output.stderr)
    );
    assert_eq!(executable_output.stdout, "ok:café:日本語:😀".as_bytes());

    // 5. Forward-slash absolute path (`C:/...`) on Windows
    let forward_application_build = project::omega_path_literal(&verbatim_application_build);
    let forward_output_directory = project::omega_path_literal(&verbatim_base.join("forward_out"));
    let forward_run = project::omega(scratch.path(), &["run", &forward_application_build]);
    assert_no_panic(&forward_run, "windows forward-slash omega run");
    assert!(
        forward_run.status.success(),
        "windows forward-slash omega run failed:\n{}",
        String::from_utf8_lossy(&forward_run.stderr)
    );
    assert_eq!(forward_run.stdout, "ok:café:日本語:😀".as_bytes());

    let forward_build = project::omega(
        scratch.path(),
        &[
            "build",
            "--build-dir",
            &forward_output_directory,
            &forward_application_build,
        ],
    );
    assert_no_panic(&forward_build, "windows forward-slash omega build");
    assert!(
        forward_build.status.success(),
        "windows forward-slash omega build failed:\n{}",
        String::from_utf8_lossy(&forward_build.stderr)
    );
}
