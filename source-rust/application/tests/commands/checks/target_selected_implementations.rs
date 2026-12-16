/*

The Build, not the source, chooses which implementation backs a requirement on
each target (`wiki/spec/build/provider_selection.md`, "Build-owned target
selection"). A program declares ordinary named implementations, none of them
marked with a target, and its Build has one `Build::select_provider` row per
target.

The positive program exercises the host row in the compiled executable and
interprets the row for each hosted target. Its twin drops the
`windows_x86_64` row: the three implementations are still in scope, but the
compiler must refuse the program for that target rather than pick one.

*/

use super::{project, support};

use std::path::{Path, PathBuf};
use std::process::Output;

fn fixture(relative: &str) -> PathBuf {
    support::repository_root().join(relative)
}

fn omega_run(directory: &Path, extra: &[&str]) -> Output {
    project::omega(directory, &[&["run"][..], extra, &["build.omg"]].concat())
}

fn printed(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn assert_interpreted_and_compiled_return(directory: &Path) {
    let interpreted = omega_run(directory, &[]);
    let text = printed(&interpreted);
    assert!(
        interpreted.status.success() && interpreted.stdout.is_empty(),
        "{text}"
    );
    let compiled = project::build_and_run(directory, &["build.omg"]);
    assert!(compiled.status.success(), "{compiled:?}");
}

#[test]
fn each_target_runs_the_implementation_its_build_row_selects() {
    let directory = fixture("tests/fixtures/providers/run/target_selected_implementation");
    assert_interpreted_and_compiled_return(&directory);
    for target in [
        "windows_x86_64",
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
    ] {
        let output = omega_run(&directory, &["--target", target]);
        let text = printed(&output);
        assert!(output.status.success(), "{target}: {text}");
        assert!(output.stdout.is_empty(), "{target}: {text}");
    }
}

#[test]
fn a_target_without_a_build_row_has_no_implementation() {
    let directory = fixture(
        "source-rust/application/tests/fixtures/build/fail/target_selected_implementation_missing_row",
    );
    let output = omega_run(
        &directory,
        // Both requirements share one cause; ask for every diagnostic so the
        // assertions below check both exact missing selections.
        &["--verbose", "--target", "windows_x86_64"],
    );
    let text = printed(&output);
    assert!(!output.status.success(), "{text}");
    for member in ["record", "no_follow_flag"] {
        let refusal = format!(
            "boundary requirement `TargetConstants::{member}` has no provider on target \
             `windows_x86_64`: the Build selects none and the target package declares no default"
        );
        assert!(text.contains(&refusal), "{text}");
    }
}

#[test]
fn applied_services_keep_their_separate_selected_implementations() {
    let directory =
        fixture("source-rust/application/tests/fixtures/providers/run/applied_boundary_providers");
    assert_interpreted_and_compiled_return(&directory);
}

#[test]
fn an_implementation_of_another_service_application_is_refused() {
    let directory =
        fixture("source-rust/application/tests/fixtures/providers/fail/applied_boundary_providers");
    let output = omega_run(&directory, &[]);
    let text = printed(&output);
    assert!(!output.status.success(), "{text}");
    assert!(
        text.contains(
            "provider `First` does not satisfy the selected application of `|app|::Service`"
        ),
        "{text}"
    );
}

// A selected implementation is checked in its conformance witness, where its
// nested `machine ok() -> i32 ensures result == 0i32 { 0i32 }` declares its
// result contract (`wiki/spec/language/state_contracts.md`, "Explicit call
// contracts") and proves the implementation's `ensures result == 0i32`; the
// twin's `ok()` ensures and returns 1, so `Evaluator::evaluate`'s `ensures`
// fails.
#[test]
fn a_selected_implementation_uses_its_nested_machines_results() {
    let positive = "source-rust/application/tests/fixtures/providers/run/nested_result_summary";
    let negative = "source-rust/application/tests/fixtures/providers/fail/nested_result_summary";
    let source =
        |directory: &str| std::fs::read_to_string(fixture(directory).join("main.omg")).unwrap();
    let body = |text: &str| text[text.find("boundary trait").unwrap()..].to_owned();
    assert_eq!(
        body(&source(positive)).replace(
            "        machine ok() -> i32 ensures result == 0i32 {\n            0i32\n",
            "        machine ok() -> i32 ensures result == 1i32 {\n            1i32\n",
        ),
        body(&source(negative))
    );
    assert_interpreted_and_compiled_return(&fixture(positive));
    let output = omega_run(&fixture(negative), &[]);
    let text = printed(&output);
    assert!(!output.status.success(), "{text}");
    assert!(
        text.contains(
            "cannot prove ensures contract for exit from Evaluator::evaluate at statement 1: result == 0"
        ),
        "{text}"
    );
}

fn compile_targets(project: &Path, output: &Path, targets: &[&str], options: &[&str]) -> Output {
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .current_dir(project)
        .args(options)
        .arg("--timings")
        .arg("--build-dir")
        .arg(output);
    for target in targets {
        command.args(["--target", target]);
    }
    command
        .arg("build.omg")
        .output()
        .expect("build selected targets")
}

fn assert_source_phase_count(output: &Output, stage: &str, expected: usize) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    let work: Vec<_> = stderr
        .lines()
        .filter(|line| line.contains(" ms  Product (") && line.contains(stage))
        .collect();
    assert_eq!(work.len(), 1, "{stage}: {stderr}");
    let marker = format!("[n={expected}]");
    let marker_with_stats = format!("[n={expected}]  (");
    assert!(
        work[0].ends_with(&marker) || work[0].contains(&marker_with_stats),
        "{stage}: {stderr}"
    );
}

fn assert_one_source_phase(output: &Output, stage: &str) {
    assert_source_phase_count(output, stage, 1);
}

fn assert_source_publications(output: &Output, expected: usize) {
    for stage in [
        "Psi 06: LoweredProgram -> CheckedProgram",
        "terminal-production/publication:",
    ] {
        assert_source_phase_count(output, stage, expected);
    }
}

fn assert_one_source_publication(output: &Output) {
    assert_source_publications(output, 1);
}

#[test]
fn a_package_without_entries_shares_its_source_check_across_targets() {
    let project = fixture(
        "source-rust/application/tests/fixtures/build/pass/product_entry_query_product_scope_alias/helper",
    );
    let output = platform_custody::temporary_directory::TemporaryDirectory::create(
        "checked-package-without-entries",
        false,
    )
    .unwrap();
    let result = compile_targets(
        &project,
        output.path(),
        &["linux_x86_64", "windows_x86_64"],
        &["--check"],
    );
    let text = printed(&result);
    assert!(result.status.success(), "{text}");
    assert_eq!(text.matches("wrote_output=false").count(), 2, "{text}");
    assert_one_source_phase(&result, "Psi 06: LoweredProgram -> CheckedProgram");
}

#[test]
fn a_native_batch_publishes_source_once_and_realizes_each_targets_own_provider() {
    let project = fixture("tests/fixtures/providers/run/target_selected_implementation");
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "native-batch-providers",
        false,
    )
    .unwrap();
    let targets = ["linux_x86_64", "windows_x86_64"];
    let batch = scratch.path().join("batch");
    let output = compile_targets(&project, &batch, &targets, &["build"]);
    assert!(output.status.success(), "{}", printed(&output));
    assert_one_source_publication(&output);
    for (target, file) in targets
        .into_iter()
        .zip(["omega-program", "omega-program.exe"])
    {
        let single = scratch.path().join(target);
        let output = compile_targets(&project, &single, &[target], &["build"]);
        assert!(output.status.success(), "{}", printed(&output));
        let single = std::fs::read(single.join(file)).unwrap();
        let batch = std::fs::read(batch.join(target).join(file)).unwrap();
        assert!(
            batch == single,
            "batch and single-target executables differ for {target}"
        );
    }
}

#[test]
fn a_shared_publication_keeps_target_specific_provider_failures_independent() {
    let project = fixture(
        "source-rust/application/tests/fixtures/build/fail/target_selected_implementation_missing_row",
    );
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "native-batch-missing-provider",
        false,
    )
    .unwrap();
    let output = compile_targets(
        &project,
        scratch.path(),
        &["linux_x86_64", "windows_x86_64"],
        &["build"],
    );
    assert_eq!(output.status.code(), Some(1), "{}", printed(&output));
    assert_one_source_publication(&output);
    let text = printed(&output);
    assert!(
        text.contains("has no provider on target `windows_x86_64`"),
        "{text}"
    );
    assert!(
        scratch.path().join("linux_x86_64/omega-program").is_file(),
        "{text}"
    );
    assert!(
        !scratch
            .path()
            .join("windows_x86_64/omega-program.exe")
            .exists(),
        "{text}"
    );
}

#[test]
fn a_batch_emits_alpha_and_linux_while_reporting_an_unbound_windows_entry() {
    let directory = project::stage(
        "different-entry-rows",
        &[
            ("main.omg", "machine main() {}"),
            (
                "build.omg",
                r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "one_native_entry" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, alpha_bootstrap::ProgramEntry, |app|::main);
}"#,
            ),
        ],
    );
    for (mode, options) in [("native", &["build"][..]), ("check", &["--check"][..])] {
        let out = directory.path().join(mode);
        let result = compile_targets(
            directory.path(),
            &out,
            &["alpha_bootstrap", "windows_x86_64", "linux_x86_64"],
            options,
        );
        let text = printed(&result);
        assert_eq!(result.status.code(), Some(1), "{text}");
        // Linux and Windows share an x86 feature baseline. Alpha has its own
        // partition even though all three have 64-bit addresses.
        assert_source_publications(&result, 2);
        assert!(!text.contains("target alpha_bootstrap failed"), "{text}");
        assert_eq!(
            out.join("alpha_bootstrap/omega-program.tape").is_file(),
            mode == "native",
            "{text}"
        );
        assert!(text.contains("has no bound required root slot"), "{text}");
        assert!(!text.contains("target linux_x86_64 failed"), "{text}");
        assert_eq!(
            out.join("linux_x86_64/omega-program").is_file(),
            mode == "native",
            "{text}"
        );
    }
}

#[test]
fn a_checked_batch_judges_source_once_and_requires_each_requested_provider_row() {
    let targets = ["linux_x86_64", "windows_x86_64"];
    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "checked-target-rows",
        false,
    )
    .unwrap();
    for (case, project, successful) in [
        (
            "complete",
            "tests/fixtures/providers/run/target_selected_implementation",
            true,
        ),
        (
            "missing",
            "source-rust/application/tests/fixtures/build/fail/target_selected_implementation_missing_row",
            false,
        ),
    ] {
        let output = compile_targets(
            &fixture(project),
            &directory.path().join(case),
            &targets,
            &["--check"],
        );
        let text = printed(&output);
        assert_eq!(output.status.success(), successful, "{text}");
        // `--check` judges all five declared hosted targets across their three
        // CPU-feature partitions (`x86_64`, `linux_arm64`, `macos_arm64`, #13017).
        assert_source_publications(&output, 3);
        assert!(!text.contains("target linux_x86_64 failed"), "{text}");
        assert_eq!(
            text.matches("wrote_output=false").count(),
            if successful { 2 } else { 1 },
            "{text}"
        );
        if !successful {
            assert!(text.contains("target windows_x86_64 failed"), "{text}");
            assert!(text.contains("boundary requirement `TargetConstants::record` has no provider on target `windows_x86_64`"), "{text}");
        }
    }
}

#[test]
fn a_checked_batch_reports_shared_source_advisories_once() {
    let directory = project::stage(
        "checked-batch-shared-advisories",
        &[
            (
                "main.omg",
                r#"machine halt() crashes Trap { crash Trap; }
machine main() crashes Trap {
    halt();
    let unused: u8 = 0u8;
}"#,
            ),
            (
                "build.omg",
                r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "shared_advisories" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}"#,
            ),
        ],
    );
    let output = compile_targets(
        directory.path(),
        &directory.path().join("out"),
        &["linux_x86_64", "windows_x86_64"],
        &["--check"],
    );
    let text = printed(&output);
    assert!(output.status.success(), "{text}");
    assert_one_source_publication(&output);
    assert_eq!(
        text.matches("warning: unreachable statement").count(),
        1,
        "{text}"
    );
}
