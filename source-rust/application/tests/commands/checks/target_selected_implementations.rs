// Verifies Build-owned target provider selection across single-target runs, missing-row refusals,
// nested result contracts, and multi-target batch compilation (`wiki/spec/build/provider_selection.md`).

use super::{build_manifest, project, support};
use std::path::{Path, PathBuf};
use std::process::Output;

fn fixture_path(relative_path: &str) -> PathBuf {
    support::repository_root().join(relative_path)
}

fn run_build_manifest(directory: &Path, extra_arguments: &[&str]) -> Output {
    project::omega(
        directory,
        &[&["run"][..], extra_arguments, &["build.omg"]].concat(),
    )
}

fn assert_interpreted_and_compiled_return(directory: &Path) {
    let interpreted = run_build_manifest(directory, &[]);
    let report = project::combined_output(&interpreted);
    assert!(
        interpreted.status.success() && interpreted.stdout.is_empty(),
        "{report}"
    );
    let compiled = project::build_and_run(directory, &["build.omg"]);
    assert!(compiled.status.success(), "{compiled:?}");
}

fn compile_targets(
    project_directory: &Path,
    output_directory: &Path,
    targets: &[&str],
    options: &[&str],
) -> Output {
    let mut command = project::omega_command(project_directory);
    command
        .args(options)
        .arg("--timings")
        .arg("--build-dir")
        .arg(output_directory);
    for target_name in targets {
        command.args(["--target", target_name]);
    }
    command
        .arg("build.omg")
        .output()
        .expect("build selected targets")
}

fn assert_source_phase_count(output: &Output, stage: &str, expected_count: usize) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    let matching_rows: Vec<_> = stderr
        .lines()
        .filter(|line| line.contains(" ms  Product (") && line.contains(stage))
        .collect();
    assert_eq!(matching_rows.len(), 1, "{stage}: {stderr}");
    let exact_marker = format!("[n={expected_count}]");
    let stats_marker = format!("[n={expected_count}]  (");
    assert!(
        matching_rows[0].ends_with(&exact_marker) || matching_rows[0].contains(&stats_marker),
        "{stage}: {stderr}"
    );
}

fn assert_source_publications(output: &Output, expected_count: usize) {
    for stage in [
        "Psi 06: LoweredProgram -> CheckedProgram",
        "Psi 07: CheckedPublicationModule -> TerminalProgramProduct",
    ] {
        assert_source_phase_count(output, stage, expected_count);
    }
}

#[test]
fn each_target_runs_the_implementation_its_build_row_selects() {
    let directory = fixture_path("tests/fixtures/providers/run/target_selected_implementation");
    assert_interpreted_and_compiled_return(&directory);
    for target_name in [
        "windows_x86_64",
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
    ] {
        let output = run_build_manifest(&directory, &["--target", target_name]);
        let report = project::combined_output(&output);
        assert!(
            output.status.success() && output.stdout.is_empty(),
            "{target_name}: {report}"
        );
    }
}

#[test]
fn a_target_without_a_build_row_has_no_implementation() {
    let directory =
        project::fixture_directory("build/fail/target_selected_implementation_missing_row");
    // Both requirements share one cause; ask for every diagnostic so the assertions below
    // check both exact missing selections.
    let output = run_build_manifest(&directory, &["--verbose", "--target", "windows_x86_64"]);
    project::assert_output_refused(
        &output,
        &[
            "boundary requirement `TargetConstants::record` has no provider on target `windows_x86_64`: the Build selects none and the target package declares no default",
            "boundary requirement `TargetConstants::no_follow_flag` has no provider on target `windows_x86_64`: the Build selects none and the target package declares no default",
        ],
        "missing windows_x86_64 provider row",
    );
}

#[test]
fn applied_services_keep_their_separate_selected_implementations() {
    assert_interpreted_and_compiled_return(&project::fixture_directory(
        "providers/run/applied_boundary_providers",
    ));
}

#[test]
fn an_implementation_of_another_service_application_is_refused() {
    let directory = project::fixture_directory("providers/fail/applied_boundary_providers");
    let output = run_build_manifest(&directory, &[]);
    project::assert_output_refused(
        &output,
        &["provider `First` does not satisfy the selected application of `|app|::Service`"],
        "applied boundary provider mismatch",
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
    let positive_directory = project::fixture_directory("providers/run/nested_result_summary");
    let negative_directory = project::fixture_directory("providers/fail/nested_result_summary");
    let trait_tail = |directory: &Path| {
        let source = std::fs::read_to_string(directory.join("main.omg")).unwrap();
        source[source.find("boundary trait").unwrap()..].to_owned()
    };
    assert_eq!(
        trait_tail(&positive_directory).replace(
            "        machine ok() -> i32 ensures result == 0i32 {\n            0i32\n",
            "        machine ok() -> i32 ensures result == 1i32 {\n            1i32\n",
        ),
        trait_tail(&negative_directory)
    );
    assert_interpreted_and_compiled_return(&positive_directory);
    let output = run_build_manifest(&negative_directory, &[]);
    project::assert_output_refused(
        &output,
        &[
            "cannot prove ensures contract for exit from Evaluator::evaluate at statement 1: result == 0",
        ],
        "nested result summary refusal",
    );
}

#[test]
fn a_package_without_entries_shares_its_source_check_across_targets() {
    let project_directory =
        project::fixture_directory("build/pass/product_entry_query_product_scope_alias/helper");
    let scratch_directory = project::stage("checked-package-without-entries", &[]);
    let output = compile_targets(
        &project_directory,
        scratch_directory.path(),
        &["linux_x86_64", "windows_x86_64"],
        &["--check"],
    );
    let report = project::assert_output_succeeds(&output, "entryless package check");
    assert_eq!(report.matches("wrote_output=false").count(), 2, "{report}");
    assert_source_phase_count(&output, "Psi 06: LoweredProgram -> CheckedProgram", 1);
}

#[test]
fn a_native_batch_publishes_source_once_and_realizes_each_targets_own_provider() {
    let project_directory =
        fixture_path("tests/fixtures/providers/run/target_selected_implementation");
    let scratch_directory = project::stage("native-batch-providers", &[]);
    let targets = ["linux_x86_64", "windows_x86_64"];
    let batch_directory = scratch_directory.path().join("batch");
    let batch_output = compile_targets(&project_directory, &batch_directory, &targets, &["build"]);
    project::assert_output_succeeds(&batch_output, "native batch build");
    assert_source_publications(&batch_output, 1);

    for (target_name, binary_name) in targets.into_iter().zip([
        "target_selected_implementation",
        "target_selected_implementation.exe",
    ]) {
        let single_directory = scratch_directory.path().join(target_name);
        let single_output = compile_targets(
            &project_directory,
            &single_directory,
            &[target_name],
            &["build"],
        );
        project::assert_output_succeeds(&single_output, target_name);
        let single_bytes = std::fs::read(single_directory.join(binary_name)).unwrap();
        let batch_bytes =
            std::fs::read(batch_directory.join(target_name).join(binary_name)).unwrap();
        assert!(
            batch_bytes == single_bytes,
            "batch and single-target executables differ for {target_name}"
        );
    }
}

#[test]
fn a_shared_publication_keeps_target_specific_provider_failures_independent() {
    let project_directory =
        project::fixture_directory("build/fail/target_selected_implementation_missing_row");
    let scratch_directory = project::stage("native-batch-missing-provider", &[]);
    let output = compile_targets(
        &project_directory,
        scratch_directory.path(),
        &["linux_x86_64", "windows_x86_64"],
        &["build"],
    );
    let report = project::combined_output(&output);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert_source_publications(&output, 1);
    assert!(
        report.contains("has no provider on target `windows_x86_64`"),
        "{report}"
    );
    assert!(
        scratch_directory
            .path()
            .join("linux_x86_64/target_selected_implementation_missing_row")
            .is_file(),
        "{report}"
    );
    assert!(
        !scratch_directory
            .path()
            .join("windows_x86_64/target_selected_implementation_missing_row.exe")
            .exists(),
        "{report}"
    );
}

#[test]
fn a_batch_emits_alpha_and_linux_while_reporting_an_unbound_windows_entry() {
    let manifest = build_manifest::hosted_application_manifest(
        "one_native_entry",
        "|app|::main",
        &["linux_x86_64", "alpha_bootstrap"],
        &[],
        &[],
        &[],
        "",
    );
    let scratch_directory = project::stage(
        "different-entry-rows",
        &[("main.omg", "machine main() {}"), ("build.omg", &manifest)],
    );
    for (mode, options) in [("native", &["build"][..]), ("check", &["--check"][..])] {
        let output_directory = scratch_directory.path().join(mode);
        let output = compile_targets(
            scratch_directory.path(),
            &output_directory,
            &["alpha_bootstrap", "windows_x86_64", "linux_x86_64"],
            options,
        );
        let report = project::combined_output(&output);
        assert_eq!(output.status.code(), Some(1), "{report}");
        // Linux and Windows share an x86 feature baseline. Alpha has its own
        // partition even though all three have 64-bit addresses.
        assert_source_publications(&output, 2);
        assert!(
            !report.contains("target alpha_bootstrap failed"),
            "{report}"
        );
        assert_eq!(
            output_directory
                .join("alpha_bootstrap/omega-program.tape")
                .is_file(),
            mode == "native",
            "{report}"
        );
        assert!(
            report.contains("has no bound required root slot"),
            "{report}"
        );
        assert!(!report.contains("target linux_x86_64 failed"), "{report}");
        assert_eq!(
            output_directory
                .join("linux_x86_64/one_native_entry")
                .is_file(),
            mode == "native",
            "{report}"
        );
    }
}

#[test]
fn a_checked_batch_judges_source_once_and_requires_each_requested_provider_row() {
    let targets = ["linux_x86_64", "windows_x86_64"];
    let scratch_directory = project::stage("checked-target-rows", &[]);
    for (case_name, fixture_relative, should_succeed) in [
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
            &fixture_path(fixture_relative),
            &scratch_directory.path().join(case_name),
            &targets,
            &["--check"],
        );
        let report = project::combined_output(&output);
        assert_eq!(output.status.success(), should_succeed, "{report}");
        // `--check` judges all five declared hosted targets across their three
        // CPU-feature partitions (`x86_64`, `linux_arm64`, `macos_arm64`, #13017).
        assert_source_publications(&output, 3);
        assert!(!report.contains("target linux_x86_64 failed"), "{report}");
        assert_eq!(
            report.matches("wrote_output=false").count(),
            if should_succeed { 2 } else { 1 },
            "{report}"
        );
        if !should_succeed {
            assert!(report.contains("target windows_x86_64 failed"), "{report}");
            assert!(
                report.contains(
                    "boundary requirement `TargetConstants::record` has no provider on target `windows_x86_64`"
                ),
                "{report}"
            );
        }
    }
}

#[test]
fn a_checked_batch_reports_shared_source_advisories_once() {
    let manifest = build_manifest::hosted_application_manifest(
        "shared_advisories",
        "|app|::main",
        &["linux_x86_64", "windows_x86_64"],
        &[],
        &[],
        &[],
        "",
    );
    let scratch_directory = project::stage(
        "checked-batch-shared-advisories",
        &[
            (
                "main.omg",
                "machine halt() crashes Trap { crash Trap; }\n\
machine main() crashes Trap {\n\
    halt();\n\
    let unused: u8 = 0u8;\n\
}",
            ),
            ("build.omg", &manifest),
        ],
    );
    let output = compile_targets(
        scratch_directory.path(),
        &scratch_directory.path().join("out"),
        &["linux_x86_64", "windows_x86_64"],
        &["--check"],
    );
    let report = project::assert_output_succeeds(&output, "checked batch shared advisories");
    assert_source_publications(&output, 1);
    assert_eq!(
        report.matches("warning: unreachable statement").count(),
        1,
        "{report}"
    );
}
