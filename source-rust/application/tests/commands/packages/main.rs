// Integration test suite for `omega packages` admission, lockfile review, and package boundary
// enforcement.
//
// Each submodule stages a small package or consumer-dependency graph into a temporary directory
// via `project` and runs `omega packages update` or `omega --check` offline against explicit
// targets. We verify that package review preserves public contract definitions and facts,
// enforces domain issuance and native-binding/service audits, isolates root custody, and
// refuses broken or unreviewed dependency updates without overwriting the existing `omega.lock`.

#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

mod freestanding;
mod package_contract_definition;
mod package_contract_facts;
mod package_contract_length;
mod package_domain_issuance;
mod package_native_bindings;
mod package_opaque_review;
mod package_provider_review;
mod package_root_isolation;
mod package_service_audits;
mod package_signature_retention;
mod package_torture_lock_audit;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fmt::Write;
use std::path::Path;
use std::process::Output;

pub(crate) fn run_omega_with_library(working_directory: &Path, arguments: &[&str]) -> Output {
    project::omega_command(working_directory)
        .env("OMEGA_LIBRARY_ROOT", project::library_root_directory())
        .args(arguments)
        .output()
        .expect("omega runs")
}

pub(crate) fn assert_omega_with_library_succeeds(
    working_directory: &Path,
    arguments: &[&str],
) -> Output {
    let output = run_omega_with_library(working_directory, arguments);
    assert!(
        output.status.success(),
        "omega {arguments:?} failed:\n{}",
        project::combined_output(&output)
    );
    output
}

pub(crate) fn assert_omega_with_library_fails(
    working_directory: &Path,
    arguments: &[&str],
    context: &str,
) -> (Output, String) {
    let output = run_omega_with_library(working_directory, arguments);
    let report = project::combined_output(&output);
    assert!(
        !output.status.success(),
        "{context}: expected failure, got success:\n{report}"
    );
    (output, report)
}

pub(crate) fn assert_audit_with_code(
    working_directory: &Path,
    target_name: &str,
    extra_arguments: &[&str],
    expected_code: i32,
) -> String {
    let mut arguments = vec!["packages", "audit", "--offline", "--target", target_name];
    arguments.extend_from_slice(extra_arguments);
    let output = run_omega_with_library(working_directory, &arguments);
    let report = String::from_utf8(output.stdout).unwrap();
    assert_eq!(
        output.status.code(),
        Some(expected_code),
        "{report}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    report
}

pub(crate) fn package_manifest(package_name: &str) -> String {
    format!(
        "machine build(builder: @mutable BuildPlan) {{\n    builder.product = BuildProduct::Package {{ name: \"{package_name}\" }};\n}}\n"
    )
}

pub(crate) fn package_manifest_with_dependencies(
    package_name: &str,
    dependencies: &[(&str, &str)],
) -> String {
    let mut manifest = String::new();
    if !dependencies.is_empty() {
        manifest.push_str("use {omega}/build/dependency.omg;\n");
    }
    writeln!(manifest, "machine build(plan: @mutable BuildPlan) {{").unwrap();
    writeln!(
        manifest,
        "    plan.product = BuildProduct::Package {{ name: \"{package_name}\" }};"
    )
    .unwrap();
    for (dependency_index, (location, alias)) in dependencies.iter().enumerate() {
        writeln!(
            manifest,
            "    mutable dep_{dependency_index}: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"{location}\" }});\n    |dependency|::with_alias(@mutable dep_{dependency_index}, \"{alias}\");\n    _ = Build::dependency(plan, dep_{dependency_index});"
        )
        .unwrap();
    }
    manifest.push_str("}\n");
    manifest
}

pub(crate) fn application_manifest_with_dependencies(
    application_name: &str,
    target_name: &str,
    dependencies: &[(&str, &str)],
) -> String {
    let mut manifest = String::from("use main.omg as app;\n");
    if !dependencies.is_empty() {
        manifest.push_str("use {omega}/build/dependency.omg;\n");
    }
    writeln!(manifest, "machine build(plan: @mutable BuildPlan) {{").unwrap();
    writeln!(
        manifest,
        "    plan.product = BuildProduct::Application {{ name: \"{application_name}\" }};"
    )
    .unwrap();
    for (dependency_index, (location, alias)) in dependencies.iter().enumerate() {
        writeln!(
            manifest,
            "    mutable dep_{dependency_index}: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"{location}\" }});\n    |dependency|::with_alias(@mutable dep_{dependency_index}, \"{alias}\");\n    _ = Build::dependency(plan, dep_{dependency_index});"
        )
        .unwrap();
    }
    writeln!(
        manifest,
        "    Build::bind(plan, {target_name}::ProgramEntry, |app|::main);\n}}"
    )
    .unwrap();
    manifest
}

pub(crate) fn assert_staged_update_succeeds(
    directory_prefix: &str,
    files: &[(&str, &str)],
    arguments: &[&str],
) -> TemporaryDirectory {
    let scratch_directory = project::stage(directory_prefix, files);
    let (accepted, diagnostic) =
        project::status(&project::omega(scratch_directory.path(), arguments));
    assert!(accepted, "{diagnostic}");
    scratch_directory
}

pub(crate) fn assert_staged_update_refused(
    directory_prefix: &str,
    files: &[(&str, &str)],
    arguments: &[&str],
    context: &str,
    expected_any_fragments: &[&str],
) -> String {
    let scratch_directory = project::stage(directory_prefix, files);
    let (accepted, diagnostic) =
        project::status(&project::omega(scratch_directory.path(), arguments));
    assert!(!accepted, "{context}");
    if !expected_any_fragments.is_empty() {
        assert!(
            expected_any_fragments
                .iter()
                .any(|fragment| diagnostic.contains(fragment)),
            "{context}: expected one of {expected_any_fragments:?}, got:\n{diagnostic}"
        );
    }
    diagnostic
}

#[test]
fn source_audit_explains_invalid_file_urls() {
    let output = project::omega_command(Path::new("."))
        .args([
            "packages",
            "audit",
            "--kind",
            "local",
            "file://host/package",
        ])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(64));
    assert_eq!(
        String::from_utf8(output.stderr).unwrap().trim(),
        "invalid package source request: expected an absolute file URL such as file:///path"
    );
}
