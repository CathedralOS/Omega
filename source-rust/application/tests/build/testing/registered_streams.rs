// Verifies that registered tests receive independent snapshotted stdin copies and judge stdout/stderr expectations independently on both engines.
#![cfg(any(
    all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(
        target_os = "windows",
        any(target_arch = "x86_64", target_arch = "aarch64")
    )
))]

use super::project;

#[cfg(target_os = "linux")]
const BUILD: &str = include_str!("../../fixtures/build/run/registered_streams/build.omg");
#[cfg(target_os = "linux")]
const PROGRAM: &str = include_str!("../../fixtures/build/run/registered_streams/main.omg");

#[cfg(windows)]
const BUILD: &str = r#"use {omega}/language/core/process/external_binding.omg as native;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "registered_streams" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::Streams::read>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: "msvcrt.dll", export: "_read" } });
    Build::bind_native::<|app|::Streams::write>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: "msvcrt.dll", export: "_write" } });
    Build::bind_native::<|app|::Streams::setmode>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: "msvcrt.dll", export: "_setmode" } });
    Build::bind_native::<|app|::Streams::read>(builder, windows_arm64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: "msvcrt.dll", export: "_read" } });
    Build::bind_native::<|app|::Streams::write>(builder, windows_arm64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: "msvcrt.dll", export: "_write" } });
    Build::bind_native::<|app|::Streams::setmode>(builder, windows_arm64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: "msvcrt.dll", export: "_setmode" } });

    _ = builder.tests.group::<|app|::Checks::empty_input>();
    let echo: TestGroup = builder.tests.group::<|app|::Checks::echo>();
    mutable bytes: [u8; 2] = [57, 57];
    TestGroup::stdin(echo, @bytes[..]);
    bytes[0] = 52;
    TestGroup::expect(echo, TestOutput::Stdout, "99");
    TestGroup::expect(echo, TestOutput::Stderr, "!");
}
"#;

#[cfg(windows)]
const PROGRAM: &str = r#"use {omega}/language/core/authority/process_authority.omg;

boundary trait Streams {
    machine read(fd: i32, byte: @mutable u8, count: u32) -> i32 reaches |process_authority|::StandardInput;
    machine write(fd: i32, byte: @u8, count: u32) -> i32 reaches |process_authority|::StandardOutput;
    machine setmode(fd: i32, mode: i32) -> i32 reaches none;
}

trait Checks {
    machine empty_input() reaches |process_authority|::StandardInput crashes? Trap;
    machine echo() reaches |process_authority|::StandardInput + |process_authority|::StandardOutput crashes? Trap;
}

machine default_input_is_empty() satisfies Checks::empty_input crashes? Trap {
    mutable byte: u8 = 17;
    _ = Streams::setmode(0, 32768);
    let read: i32 = Streams::read(0, @mutable byte, 1);
    transition read == 0 && byte == 17u8 {
        true -> passed(),
        _ -> failed()
    }
    machine passed() {}
    machine failed() crashes? Trap { crash Trap; }
}

machine first_echo() satisfies Checks::echo crashes? Trap { echo(); }
machine second_echo() satisfies Checks::echo crashes? Trap { echo(); }

machine echo() reaches |process_authority|::StandardInput + |process_authority|::StandardOutput crashes? Trap {
    _ = Streams::setmode(0, 32768);
    _ = Streams::setmode(1, 32768);
    _ = Streams::setmode(2, 32768);
    mutable byte: u8 = 0;
    let first: i32 = Streams::read(0, @mutable byte, 1);
    let written_first: i32 = Streams::write(1, @byte, 1);
    let second: i32 = Streams::read(0, @mutable byte, 1);
    let written_second: i32 = Streams::write(1, @byte, 1);
    let eof: i32 = Streams::read(0, @mutable byte, 1);
    let punctuation: u8 = 33;
    let written_stderr: i32 = Streams::write(2, @punctuation, 1);
    transition first == 1 && written_first == 1 && second == 1 && written_second == 1 && eof == 0 && written_stderr == 1 {
        true -> passed(),
        _ -> failed()
    }
    machine passed() {}
    machine failed() crashes? Trap { crash Trap; }
}

machine main() {}
"#;

fn compare(configuration: &str) -> (bool, String) {
    let host = target::TargetProfile::host_if_supported().unwrap();
    project::check(
        "registered-streams",
        &[("build.omg", configuration), ("main.omg", PROGRAM)],
        &[
            "build",
            "--compare-tests",
            "--target",
            host.target_name(),
            "build.omg",
        ],
    )
}

#[test]
fn every_test_and_engine_replays_an_independent_copy_of_finite_stdin() {
    let (success, output) = compare(BUILD);
    assert!(success, "{output}");
    for (test, group) in [
        ("first_echo", "echo"),
        ("second_echo", "echo"),
        ("default_input_is_empty", "empty_input"),
    ] {
        let row = output
            .lines()
            .find(|row| row.contains(&format!("test `{test}` in group `Checks::{group}`")))
            .unwrap_or_else(|| panic!("{output}"));
        assert!(
            row.contains("passed on Psi interpreter, native")
                && row.contains("native/Psi comparison agrees"),
            "{row}"
        );
    }
}

fn binary_echo(before_expectation: &str) -> String {
    BUILD
        .replace("[57, 57]", "[0, 255]")
        .replace("bytes[0] = 52;", before_expectation)
        .replace(
            r#"TestGroup::expect(echo, TestOutput::Stdout, "99");"#,
            "TestGroup::expect(echo, TestOutput::Stdout, @bytes[..]); bytes[1] = 1;",
        )
}

#[test]
fn binary_stdin_and_expectations_are_snapshotted_before_mutation() {
    let (success, output) = compare(&binary_echo(""));
    assert!(success, "{output}");
    for test in ["first_echo", "second_echo"] {
        let row = output
            .lines()
            .find(|row| row.contains(&format!("test `{test}` in group `Checks::echo`")))
            .unwrap_or_else(|| panic!("{output}"));
        assert!(
            row.contains("passed on Psi interpreter, native")
                && row.contains("native/Psi comparison agrees"),
            "{row}"
        );
    }
}

#[test]
fn matching_wrong_output_fails_each_engine_and_keeps_the_comparison() {
    for (config, mismatch) in [
        (
            binary_echo("bytes[1] = 254;"),
            "stdout byte 1: expected 0xfe, observed 0xff",
        ),
        (
            BUILD.replace("\"99\"", "\"42\""),
            "stdout byte 0: expected 0x34, observed 0x39",
        ),
        (
            BUILD.replace("\"!\"", "\"\""),
            "stderr byte 0: expected end of stream, observed 0x21",
        ),
    ] {
        let (success, output) = compare(&config);
        assert!(!success, "{output}");
        for test in ["first_echo", "second_echo"] {
            let row = output
                .lines()
                .find(|row| row.contains(&format!("test `{test}` in group `Checks::echo`")))
                .unwrap_or_else(|| panic!("{output}"));
            assert!(
                row.contains(&format!("failed on the Psi interpreter engine: {mismatch}"))
                    && row.contains(&format!("failed on the native engine: {mismatch}"))
                    && row.contains("native/Psi comparison agrees"),
                "{row}"
            );
        }
    }
}
