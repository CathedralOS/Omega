// Verifies that constants and computed array extents fold through a single checked
// provider identity common to all realized targets and stay crash-free.

use super::program::project;
use platform_custody::temporary_directory::TemporaryDirectory;
use std::process::Command;

const BOTH: &[&str] = &[
    "--check",
    "--target",
    "linux_x86_64",
    "--target",
    "windows_x86_64",
    "build.omg",
];

fn fixture(windows: Option<&str>, alternate_value: u64) -> TemporaryDirectory {
    let windows_row = windows.map_or_else(String::new, |provider| {
        format!(
            "Build::select_provider::<|app|::Answer, |app|::{provider}>(builder, windows_x86_64);"
        )
    });
    let main_source = format!(
        "boundary trait Answer {{ machine get() -> u64 reaches none; }}
         Four satisfies Answer {{ machine get() -> u64 {{ 4u64 }} }}
         Alternate satisfies Answer {{ machine get() -> u64 {{ {alternate_value}u64 }} }}
         const CHOICE: u64 = Answer::get();
         machine main() crashes? Trap {{
             transition CHOICE == 4u64 {{ true -> {{}}, false -> {{ crash Trap; }}, }}
         }}"
    );
    let build = format!(
        "use main.omg as app;
         machine build(builder: @mutable BuildPlan) {{
             builder.product = BuildProduct::Application {{ name: \"selected_constant\" }};
             Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
             Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
             Build::select_provider::<|app|::Answer, |app|::Four>(builder, linux_x86_64);
             {windows_row}
         }}"
    );
    project::stage(
        "omega-constant-provider-rows",
        &[("main.omg", &main_source), ("build.omg", &build)],
    )
}

fn check_agreement(fixture: &TemporaryDirectory, agrees: bool) {
    let result = project::omega(fixture.path(), BOTH);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&result.stderr),
        String::from_utf8_lossy(&result.stdout)
    );
    assert_eq!(result.status.success(), agrees, "{report}");
    if !agrees {
        assert!(
            report.lines().any(|line| line.contains("provider")
                && line.contains("linux_x86_64")
                && line.contains("windows_x86_64")),
            "{report}"
        );
    }
}

#[test]
fn a_constant_folds_through_the_provider_common_to_its_targets() {
    check_agreement(&fixture(Some("Four"), 8), true);
    let single = fixture(Some("Alternate"), 8);
    let checked = project::omega(
        single.path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
    assert!(checked.status.success(), "{checked:?}");
    let psi = project::omega(
        single.path(),
        &["run", "--target", "linux_x86_64", "build.omg"],
    );
    assert!(psi.status.success(), "{psi:?}");
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let native = project::build_and_run_command(
            Command::new(env!("CARGO_BIN_EXE_omega"))
                .current_dir(single.path())
                .args(["build", "--target", "linux_x86_64", "build.omg"]),
        );
        assert!(native.compiler.status.success(), "{:?}", native.compiler);
        let execution = native.execution.unwrap();
        assert!(
            execution.status.success()
                && execution.stdout.is_empty()
                && execution.stderr.is_empty(),
            "{execution:?}"
        );
    } else {
        let built = project::omega(
            single.path(),
            &["build", "--target", "linux_x86_64", "build.omg"],
        );
        assert!(built.status.success(), "{built:?}");
        if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
            let windows_single = fixture(Some("Four"), 8);
            let build_path = windows_single.path().join("build.omg");
            let build = std::fs::read_to_string(&build_path).unwrap().replace(
                "Build::select_provider::<|app|::Answer, |app|::Four>(builder, linux_x86_64);",
                "Build::select_provider::<|app|::Answer, |app|::Alternate>(builder, linux_x86_64);",
            );
            std::fs::write(build_path, build).unwrap();
            let native = project::build_and_run_command(
                Command::new(env!("CARGO_BIN_EXE_omega"))
                    .current_dir(windows_single.path())
                    .args(["build", "--target", "windows_x86_64", "build.omg"]),
            );
            assert!(native.compiler.status.success(), "{:?}", native.compiler);
            let execution = native.execution.unwrap();
            assert!(
                execution.status.success()
                    && execution.stdout.is_empty()
                    && execution.stderr.is_empty(),
                "{execution:?}"
            );
        }
    }
}

#[test]
fn missing_and_different_provider_rows_refuse_the_shared_constant() {
    for (row, value) in [(Some("Alternate"), 4), (Some("Alternate"), 8), (None, 4)] {
        check_agreement(&fixture(row, value), false);
    }
}

#[test]
fn only_provider_calls_reached_by_the_initializer_must_agree() {
    let both = fixture(Some("Alternate"), 8);
    let main_path = both.path().join("main.omg");
    let main_source = std::fs::read_to_string(&main_path).unwrap().replace(
        "const CHOICE: u64 = Answer::get();",
        "boundary trait Used { machine get() -> u64 reaches none; }
         Common satisfies Used { machine get() -> u64 { 4u64 } }
         const CHOICE: u64 = Used::get();",
    );
    let build_path = both.path().join("build.omg");
    let build = std::fs::read_to_string(&build_path).unwrap().replace(
        "builder.product =",
        "Build::select_provider::<|app|::Used, |app|::Common>(builder, linux_x86_64);
         Build::select_provider::<|app|::Used, |app|::Common>(builder, windows_x86_64);
         builder.product =",
    );
    std::fs::write(main_path, main_source).unwrap();
    std::fs::write(build_path, build).unwrap();
    check_agreement(&both, true);
}

#[test]
fn a_provider_computed_array_extent_uses_the_same_realization_rows() {
    for (windows, agrees) in [("Four", true), ("Alternate", false)] {
        let project = fixture(Some(windows), 4);
        let file = project.path().join("main.omg");
        let source = std::fs::read_to_string(&file)
            .unwrap()
            .replace(
                "const CHOICE: u64 = Answer::get();",
                "machine width() -> u64 { Answer::get() }
                 machine last(bytes: @[u8; 4]) -> u8 { bytes[3u64] }",
            )
            .replace(
                "transition CHOICE == 4u64",
                "let bytes: [u8; width()] = [0u8,1u8,2u8,3u8];
                 let last_byte: u8 = last(@bytes);
                 transition last_byte == 3u8",
            );
        assert!(source.contains("let bytes: [u8; width()]"));
        std::fs::write(file, source).unwrap();
        check_agreement(&project, agrees);
    }
}

#[test]
fn agreement_includes_a_realized_target_whose_entry_does_not_read_the_constant() {
    let project = fixture(Some("Alternate"), 4);
    let main_path = project.path().join("main.omg");
    let build = project.path().join("build.omg");
    let source = std::fs::read_to_string(&main_path).unwrap()
        + "
 machine other_entry() {}";
    let configuration = std::fs::read_to_string(&build).unwrap().replace(
        "windows_x86_64::ProgramEntry, |app|::main",
        "windows_x86_64::ProgramEntry, |app|::other_entry",
    );
    std::fs::write(main_path, source).unwrap();
    std::fs::write(build, configuration).unwrap();
    check_agreement(&project, false);
}

#[test]
fn selecting_one_provider_still_requires_a_crash_free_computation() {
    let project = fixture(Some("Four"), 4);
    let main_path = project.path().join("main.omg");
    let source = std::fs::read_to_string(&main_path)
        .unwrap()
        .replace("reaches none;", "reaches none crashes? Trap;")
        .replace(
            "machine get() -> u64 { 4u64 }",
            "machine get() -> u64 crashes? Trap { crash Trap; }",
        );
    std::fs::write(main_path, source).unwrap();
    let output = project::omega(
        project.path(),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
    let diagnostics = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{output:?}");
    assert!(
        diagnostics.contains("crash") && diagnostics.contains("Trap"),
        "{diagnostics}"
    );
}

#[test]
fn provider_cohorts_preserve_initializer_refusals_from_selected_sources() {
    let project = fixture(Some("Alternate"), 8);
    let main = project.path().join("main.omg");
    let source = std::fs::read_to_string(&main).unwrap().replace(
        "const CHOICE: u64 = Answer::get();",
        "machine fail() -> u64 crashes? Trap { crash Trap; }
         const CHOICE: u64 = match true { true -> fail(), _ -> 4u64 };",
    );
    std::fs::write(main, source).unwrap();
    for targets in [
        &["--check", "--target", "linux_x86_64", "build.omg"][..],
        BOTH,
    ] {
        let result = project::omega(project.path(), targets);
        let report = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success(), "{report}");
        assert!(
            report.contains(
                "constant evaluation requires proof that no crash route can occur before execution"
            ) && report.contains("fail"),
            "{report}"
        );
    }
}
