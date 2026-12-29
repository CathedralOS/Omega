//! Deterministic Axis 21 end-to-end torture suite for:
//! - 2-, 3-, and 4-byte UTF-8 string literals (emoji, CJK, combining marks) and all valid
//!   escape sequences (`\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\xNN`) across LF and CRLF files,
//!   verified identically under `omega run`, native `omega build`, and `omega source format`.
//! - UTF-8 BOM, rejected `\u{...}` escapes, and invalid UTF-8 byte sequence rejection across
//!   `omega run`, `omega build`, `omega source format`, and `omega source parse` without panics.
//! - OS path extremes (spaces, dots, Unicode directory names, deep relative `../` paths,
//!   forward `/` vs native separators, and Windows `\\?\` extended-length paths) across
//!   `omega run`, `omega build`, `omega source format`, and `omega packages`.

#[path = "../support/build_manifest.rs"]
mod build_manifest;
#[path = "../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::Path;
use std::process::Output;

fn application_build_manifest() -> String {
    build_manifest::system_services_application_manifest(
        "utf8_paths_app",
        "|app|::main",
        build_manifest::ALL_HOSTED_TARGETS,
        &[],
        &[],
        &[],
        "",
    )
}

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

const PACKAGE_MAIN: &str = r#"// Package with UTF-8 comment: café 漢字 😀
public machine answer() -> u64 {
    42
}
"#;

fn expected_utf8_escapes_stdout() -> Vec<u8> {
    let nfd = "e\u{0301}";
    assert_eq!(nfd.len(), 3);
    [
        "café_Ω_Я|漢字_日本語_€|".as_bytes(),
        nfd.as_bytes(),
        "|é|😀🦀🚀𝄞|".as_bytes(),
        b"\n\r\t\0\\\"\x00\x7f\x80\xffJJ",
    ]
    .concat()
}

fn assert_no_panic(output: &Output, label: &str) {
    let report = project::combined_output(output);
    assert!(
        !report.contains("panicked at"),
        "{label}: omega panicked!\nstatus: {:?}\n{report}",
        output.status
    );
}

fn assert_omega_clean_success(working_directory: &Path, arguments: &[&str], label: &str) -> Output {
    let output = project::omega(working_directory, arguments);
    assert_no_panic(&output, label);
    assert!(
        output.status.success(),
        "{label} failed:\n{}",
        project::combined_output(&output)
    );
    output
}

#[cfg(windows)]
fn assert_omega_os_clean_success(
    working_directory: &Path,
    arguments: &[std::ffi::OsString],
    label: &str,
) -> Output {
    let output = project::omega_command(working_directory)
        .args(arguments)
        .output()
        .expect("omega process launches");
    assert_no_panic(&output, label);
    assert!(
        output.status.success(),
        "{label} failed:\n{}",
        project::combined_output(&output)
    );
    output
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
    let lf_build = application_build_manifest();
    let crlf_main = lf_main.replace('\n', "\r\n");
    let crlf_build = lf_build.replace('\n', "\r\n");

    for (label, build_source, main_source) in [
        ("lf", lf_build.as_str(), lf_main),
        ("crlf", crlf_build.as_str(), crlf_main.as_str()),
    ] {
        let scratch_directory = project::stage(
            &format!("axis21-utf8-{label}"),
            &[("build.omg", build_source), ("main.omg", main_source)],
        );
        let root_directory = scratch_directory.path();

        let ran = assert_omega_clean_success(
            root_directory,
            &["run", "build.omg"],
            &format!("omega run ({label})"),
        );
        assert_eq!(ran.stdout, expected, "omega run ({label}) stdout mismatch");

        let built = project::build_and_run(root_directory, &["build.omg"]);
        assert_no_panic(&built, &format!("omega build ({label})"));
        assert!(
            built.status.success(),
            "omega build ({label}) failed:\n{}",
            project::combined_output(&built)
        );
        assert_eq!(
            built.stdout, expected,
            "native built binary ({label}) stdout mismatch"
        );

        assert_omega_clean_success(
            root_directory,
            &["source", "format", "main.omg", "build.omg"],
            &format!("omega source format ({label})"),
        );
        assert_omega_clean_success(
            root_directory,
            &["source", "format", "--check", "main.omg", "build.omg"],
            &format!("omega source format --check ({label})"),
        );

        let ran_after_format = assert_omega_clean_success(
            root_directory,
            &["run", "build.omg"],
            &format!("omega run post-format ({label})"),
        );
        assert_eq!(
            ran_after_format.stdout, expected,
            "omega run post-format ({label}) stdout mismatch"
        );
    }

    // Formatting LF vs CRLF versions of identical source must produce identical canonical LF bytes.
    let lf_directory = project::stage("axis21-fmt-lf", &[("main.omg", lf_main)]);
    let crlf_directory = project::stage("axis21-fmt-crlf", &[("main.omg", crlf_main.as_str())]);
    assert_omega_clean_success(
        lf_directory.path(),
        &["source", "format", "main.omg"],
        "LF format",
    );
    assert_omega_clean_success(
        crlf_directory.path(),
        &["source", "format", "main.omg"],
        "CRLF format",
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
    let scratch_directory = TemporaryDirectory::create("axis21-invalid-utf8", false).unwrap();
    let build_manifest_source = application_build_manifest();

    // Per `00_source-files-to-tokens`, a single initial UTF-8 BOM is accepted trivia
    // while double or non-initial BOMs are rejected outside the lexical profile.
    let single_bom_directory = scratch_directory.path().join("single_utf8_bom");
    std::fs::create_dir_all(&single_bom_directory).unwrap();
    std::fs::write(
        single_bom_directory.join("build.omg"),
        &build_manifest_source,
    )
    .unwrap();
    std::fs::write(
        single_bom_directory.join("main.omg"),
        [b"\xef\xbb\xbf".as_slice(), b"public machine main() {}\n"].concat(),
    )
    .unwrap();
    for (label, arguments) in [
        ("source parse", &["source", "parse", "main.omg"][..]),
        ("run", &["run", "build.omg"][..]),
        ("build", &["build", "--build-dir", "out", "build.omg"][..]),
    ] {
        assert_omega_clean_success(
            &single_bom_directory,
            arguments,
            &format!("single_utf8_bom / {label}"),
        );
    }
    let format_check = project::omega(
        &single_bom_directory,
        &["source", "format", "--check", "main.omg"],
    );
    assert_no_panic(&format_check, "single_utf8_bom / source format --check");
    let format_stderr = String::from_utf8_lossy(&format_check.stderr);
    assert_eq!(format_check.status.code(), Some(1), "{format_stderr}");
    assert!(
        format_stderr.contains("needs formatting:"),
        "{format_stderr}"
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

    for (case_name, source_bytes) in invalid_cases {
        let case_directory = scratch_directory.path().join(case_name);
        std::fs::create_dir_all(&case_directory).unwrap();
        std::fs::write(case_directory.join("build.omg"), &build_manifest_source).unwrap();
        std::fs::write(case_directory.join("main.omg"), source_bytes).unwrap();

        for (command_label, arguments) in [
            ("source parse", &["source", "parse", "main.omg"][..]),
            (
                "source format --check",
                &["source", "format", "--check", "main.omg"][..],
            ),
            ("run", &["run", "build.omg"][..]),
            ("build", &["build", "--build-dir", "out", "build.omg"][..]),
        ] {
            let output = project::omega(&case_directory, arguments);
            assert_no_panic(&output, &format!("{case_name} / {command_label}"));
            assert!(
                !output.status.success(),
                "{case_name} / {command_label} unexpectedly succeeded"
            );
            assert!(
                !String::from_utf8_lossy(&output.stderr).trim().is_empty(),
                "{case_name} / {command_label} failed with empty stderr"
            );
        }
    }
}

#[test]
fn extreme_paths_spaces_dots_unicode_deep_relative_and_separators_work_across_cli() {
    let scratch_directory = TemporaryDirectory::create("axis21-paths", false).unwrap();
    let root_directory = scratch_directory.path();
    let build_manifest_source = application_build_manifest();
    let package_manifest_source = build_manifest::package_manifest("utf8_path_pkg", "", "");
    let host_target = project::host_target_name();

    let project_directories = [
        (
            "spaces",
            root_directory.join("my omega project").join("sub dir"),
        ),
        (
            "dots",
            root_directory
                .join("v1.2.3.beta")
                .join(".hidden.dir")
                .join("a..b"),
        ),
        ("unicode", root_directory.join("проект_日本語_café_🚀")),
        (
            "combined",
            root_directory
                .join("dir with spaces")
                .join("v2.0.dot")
                .join("日本語 café 🚀"),
        ),
    ];

    for (label, directory) in &project_directories {
        let application_directory = directory.join("app");
        let package_directory = directory.join("pkg");
        project::write(
            &application_directory,
            &[
                ("build.omg", &build_manifest_source),
                ("main.omg", SIMPLE_MAIN),
            ],
        );
        project::write(
            &package_directory,
            &[
                ("build.omg", &package_manifest_source),
                ("main.omg", PACKAGE_MAIN),
            ],
        );

        let format_check = project::omega(
            &application_directory,
            &["source", "format", "--check", "main.omg"],
        );
        assert_no_panic(&format_check, &format!("{label}: source format"));
        assert_omega_clean_success(
            &application_directory,
            &["source", "format", "main.omg"],
            &format!("{label}: source format apply"),
        );

        let ran = assert_omega_clean_success(
            &application_directory,
            &["run", "build.omg"],
            &format!("{label}: omega run"),
        );
        assert_eq!(ran.stdout, "ok:café:日本語:😀".as_bytes());

        let output_directory = directory.join("build out.v1 日本語");
        assert_omega_clean_success(
            &application_directory,
            &[
                "build",
                "--build-dir",
                output_directory.to_str().unwrap(),
                "build.omg",
            ],
            &format!("{label}: omega build"),
        );

        assert_omega_clean_success(
            &package_directory,
            &["packages", "update", "--offline", "--target", host_target],
            &format!("{label}: omega packages update"),
        );
    }

    // Deep relative `../` paths with forward `/` separators from a sibling nested working directory.
    let deep_directory = root_directory
        .join("nested")
        .join("a")
        .join("b")
        .join("c")
        .join("d");
    std::fs::create_dir_all(&deep_directory).unwrap();
    let relative_prefix = "../../../../../dir with spaces/v2.0.dot/日本語 café 🚀";
    let relative_app_build = format!("{relative_prefix}/app/build.omg");
    let relative_app_main = format!("{relative_prefix}/app/main.omg");
    let relative_build_directory = format!("{relative_prefix}/rel_out");
    let relative_package_directory = format!("{relative_prefix}/pkg");

    assert_omega_clean_success(
        &deep_directory,
        &["source", "format", "--check", &relative_app_main],
        "deep relative source format",
    );
    let relative_run = assert_omega_clean_success(
        &deep_directory,
        &["run", &relative_app_build],
        "deep relative omega run",
    );
    assert_eq!(relative_run.stdout, "ok:café:日本語:😀".as_bytes());
    assert_omega_clean_success(
        &deep_directory,
        &[
            "build",
            "--build-dir",
            &relative_build_directory,
            &relative_app_build,
        ],
        "deep relative omega build",
    );

    // Diagnostic span accuracy on a deliberate lex error after multi-byte UTF-8
    // inside an extreme Unicode/space path: scalar column must match across CLI commands.
    let error_directory = root_directory.join("err dir.1").join("café_😀");
    project::write(
        &error_directory,
        &[
            ("build.omg", &build_manifest_source),
            (
                "main.omg",
                "// line 1 café\npublic machine main() {\n    let s: @[u8] = \"😀\\u{1f600}\";\n}\n",
            ),
        ],
    );
    for (command_label, arguments) in [
        ("run", &["run", "build.omg"][..]),
        ("source parse", &["source", "parse", "main.omg"][..]),
        (
            "source format --check",
            &["source", "format", "--check", "main.omg"][..],
        ),
    ] {
        let output = project::omega(&error_directory, arguments);
        assert_no_panic(&output, &format!("extreme path error ({command_label})"));
        assert!(!output.status.success());
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains(":3:22:"),
            "{command_label}: expected Unicode scalar position :3:22: in diagnostic, got:\n{stderr}"
        );
    }

    assert_omega_clean_success(
        &deep_directory,
        &[
            "packages",
            "update",
            "--offline",
            "--project",
            &relative_package_directory,
            "--target",
            host_target,
        ],
        "deep relative omega packages update --project",
    );
    assert_omega_clean_success(
        &deep_directory,
        &[
            "packages",
            "audit",
            "--project",
            &relative_package_directory,
            "--target",
            host_target,
        ],
        "deep relative omega packages audit --project",
    );
}

#[cfg(windows)]
#[test]
fn windows_extended_length_verbatim_and_forward_slash_paths_work_across_cli() {
    let scratch_directory = TemporaryDirectory::create("axis21-win-verbatim", false).unwrap();
    let base_directory = scratch_directory
        .path()
        .join("win spaces")
        .join("v1.0.dot")
        .join("日本語_café");
    let application_directory = base_directory.join("app");
    let package_directory = base_directory.join("pkg");
    let build_manifest_source = application_build_manifest();
    let package_manifest_source = build_manifest::package_manifest("utf8_path_pkg", "", "");
    project::write(
        &application_directory,
        &[
            ("build.omg", &build_manifest_source),
            ("main.omg", SIMPLE_MAIN),
        ],
    );
    project::write(
        &package_directory,
        &[
            ("build.omg", &package_manifest_source),
            ("main.omg", PACKAGE_MAIN),
        ],
    );

    let verbatim_application_build =
        std::fs::canonicalize(application_directory.join("build.omg")).unwrap();
    let verbatim_application_main =
        std::fs::canonicalize(application_directory.join("main.omg")).unwrap();
    let verbatim_base = std::fs::canonicalize(&base_directory).unwrap();
    let verbatim_output_directory = verbatim_base.join("verbatim_out");
    let verbatim_package_directory = std::fs::canonicalize(&package_directory).unwrap();
    assert!(
        verbatim_application_build
            .to_string_lossy()
            .starts_with(r"\\?\"),
        "expected Windows verbatim path, got {}",
        verbatim_application_build.display()
    );

    assert_omega_os_clean_success(
        scratch_directory.path(),
        &[
            "source".into(),
            "format".into(),
            verbatim_application_main.as_os_str().to_os_string(),
        ],
        "windows verbatim source format",
    );
    let ran = assert_omega_os_clean_success(
        scratch_directory.path(),
        &[
            "run".into(),
            verbatim_application_build.as_os_str().to_os_string(),
        ],
        "windows verbatim omega run",
    );
    assert_eq!(ran.stdout, "ok:café:日本語:😀".as_bytes());
    assert_omega_os_clean_success(
        scratch_directory.path(),
        &[
            "build".into(),
            "--build-dir".into(),
            verbatim_output_directory.as_os_str().to_os_string(),
            verbatim_application_build.as_os_str().to_os_string(),
        ],
        "windows verbatim omega build",
    );

    let host_target = project::host_target_name();
    for (label, arguments) in [
        (
            "windows verbatim omega packages update --project",
            vec![
                "packages".into(),
                "update".into(),
                "--offline".into(),
                "--project".into(),
                verbatim_package_directory.as_os_str().to_os_string(),
                "--target".into(),
                host_target.into(),
            ],
        ),
        (
            "windows verbatim omega packages audit --project",
            vec![
                "packages".into(),
                "audit".into(),
                "--project".into(),
                verbatim_package_directory.as_os_str().to_os_string(),
                "--target".into(),
                host_target.into(),
            ],
        ),
    ] {
        assert_omega_os_clean_success(scratch_directory.path(), &arguments, label);
    }

    let built_executable = verbatim_output_directory.join("utf8_paths_app.exe");
    let executable_output = std::process::Command::new(&built_executable)
        .current_dir(&application_directory)
        .stdin(std::process::Stdio::null())
        .output()
        .expect("built executable runs from verbatim path");
    assert!(
        executable_output.status.success(),
        "built executable failed:\n{}",
        String::from_utf8_lossy(&executable_output.stderr)
    );
    assert_eq!(executable_output.stdout, "ok:café:日本語:😀".as_bytes());

    let forward_app_build = project::omega_path_literal(&verbatim_application_build);
    let forward_output_directory = project::omega_path_literal(&verbatim_base.join("forward_out"));
    let forward_run = assert_omega_clean_success(
        scratch_directory.path(),
        &["run", &forward_app_build],
        "windows forward-slash omega run",
    );
    assert_eq!(forward_run.stdout, "ok:café:日本語:😀".as_bytes());
    assert_omega_clean_success(
        scratch_directory.path(),
        &[
            "build",
            "--build-dir",
            &forward_output_directory,
            &forward_app_build,
        ],
        "windows forward-slash omega build",
    );
}
