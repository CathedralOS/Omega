// End-to-end CLI checks that `Build::bind_native` bindings are admitted against Product boundary
// requirements, scoped per target, and emitted into Windows and UEFI outputs.

use super::{build_manifest, project, support};
use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::Path;

const PRODUCT: &str = "\
public boundary trait Host {
    machine tick() reaches none;
    machine tock() reaches none;
}
machine main() { }
";
const SLEEP: &str = "|native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: \"kernel32.dll\", export: \"Sleep\" } }";
const OTHER: &str = "|native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: \"kernel32.dll\", export: \"SleepEx\" } }";
const BOUND_LIBRARY: &str = "\
public boundary trait Raw {
    machine read() reaches none { }
}
public machine reads() reaches none { Raw::read(); }
public machine answer() -> u32 { 73u32 }
";
const DEFAULT_BODY_REFUSAL: &str = "machine default or native-callback requirement";

fn omega_check(directory: &Path, target_name: &str) -> Result<(), String> {
    let output = project::omega(directory, &["--check", "main.omg", "--target", target_name]);
    if output.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&output.stderr).into_owned())
    }
}

fn check_product(case_name: &str, product_source: &str, bindings: &str) -> Result<(), String> {
    // Keep bindings starting on line 6 so diagnostic line assertions (`build.omg:6:`, `:7:`) stay exact.
    let build_source = format!(
        "use main.omg as app;\n\
use {{omega}}/language/core/process/external_binding.omg as native;\n\
machine build(builder: @mutable BuildPlan) {{\n\
    builder.product = BuildProduct::Application {{ name: \"bound\" }};\n\
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
{bindings}}}\n"
    );
    let scratch_directory = project::stage(
        case_name,
        &[("main.omg", product_source), ("build.omg", &build_source)],
    );
    omega_check(scratch_directory.path(), "linux_x86_64")
}

fn check_default_product(case_name: &str, bindings: &str) -> Result<(), String> {
    check_product(case_name, PRODUCT, bindings)
}

fn build_windows_fixture(fixture_name: &str, executable_name: &str) -> Vec<u8> {
    let fixture_directory = project::fixture_directory(&format!("providers/pass/{fixture_name}"));
    let output_directory = project::stage(fixture_name, &[]);
    project::assert_omega_succeeds(
        &fixture_directory,
        &[
            "build",
            "--target",
            "windows_x86_64",
            "--build-dir",
            output_directory.path().to_str().unwrap(),
            "build.omg",
        ],
    );
    std::fs::read(output_directory.path().join(executable_name)).unwrap()
}

fn check_with_bound_library(case_name: &str, main_body: &str) -> String {
    let library_build = build_manifest::package_manifest(
        "bound_library",
        "use main.omg as app;\nuse {omega}/language/core/process/external_binding.omg as native;",
        &format!("    Build::bind_native::<|app|::Raw::read>(builder, macos_arm64, {SLEEP});"),
    );
    let app_build = build_manifest::hosted_application_manifest(
        "bound_user",
        "|app|::main",
        &["windows_x86_64"],
        &[],
        &[],
        &[],
        "    mutable library: DependencyDescription = |dependency|::from_source(Source::Path { location: \"bound_library\" });\n\
    |dependency|::with_alias(@mutable library, \"bound\");\n\
    let registration: DependencyRegistration = Build::dependency(builder, library);",
    );
    let app_build = format!("use {{omega}}/build/dependency.omg;\n{app_build}");
    let main_source =
        format!("use {{bound}}/main.omg as bound;\n\nmachine main() {{\n{main_body}}}\n");
    let scratch_directory = project::stage(
        case_name,
        &[
            ("bound_library/main.omg", BOUND_LIBRARY),
            ("bound_library/build.omg", &library_build),
            ("main.omg", &main_source),
            ("build.omg", &app_build),
        ],
    );
    omega_check(scratch_directory.path(), "windows_x86_64")
        .err()
        .unwrap_or_default()
}

const WINDOWS_CONSOLE: &str = "default_console_provider_reached.exe";

fn compile_windows_console(target_name: &str, expected_machine: u16) -> TemporaryDirectory {
    let fixture_directory =
        project::workspace_fixture_directory("providers/run/default_console_provider_reached");
    let output_directory = project::stage("windows-console", &[]);
    project::assert_omega_succeeds(
        &fixture_directory,
        &[
            "build",
            "--target",
            target_name,
            "--build-dir",
            output_directory.path().to_str().unwrap(),
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    let image_bytes = std::fs::read(output_directory.path().join(WINDOWS_CONSOLE)).unwrap();
    assert!(image_bytes.starts_with(b"MZ"), "{target_name}");
    let pe_offset = u32::from_le_bytes(image_bytes[0x3c..0x40].try_into().unwrap()) as usize;
    assert_eq!(
        &image_bytes[pe_offset..pe_offset + 4],
        b"PE\0\0",
        "{target_name}"
    );
    assert_eq!(
        &image_bytes[pe_offset + 4..pe_offset + 6],
        &expected_machine.to_le_bytes(),
        "{target_name}"
    );
    for import_name in [b"msvcrt.dll\0".as_slice(), b"_write\0"] {
        assert!(
            image_bytes
                .windows(import_name.len())
                .any(|window| window == import_name),
            "{target_name}: missing import {import_name:?}"
        );
    }
    output_directory
}

// `Build::bind_native` records a target locator during Build execution before
// the Product is typed (`wiki/spec/build/foreign_bindings.md`), so Product
// typing must admit each locator and reject conflicting bindings for the same
// requirement and target.
#[test]
fn a_binding_of_each_requirement_is_admitted() {
    check_default_product(
        "control",
        &format!(
            "    Build::bind_native::<|app|::Host::tick>(builder, windows_x86_64, {SLEEP});\n\
             \x20   Build::bind_native::<|app|::Host::tock>(builder, windows_x86_64, {OTHER});\n"
        ),
    )
    .expect("the package must compile with both native bindings");
}

/// Both modules export the same trait and method with the same signature.
#[test]
fn native_services_in_separate_modules_may_share_a_name() {
    let image_bytes = build_windows_fixture("same_named_native_services", "identifiers.exe");
    for import_name in [b"GetCurrentProcessId\0".as_slice(), b"GetCurrentThreadId\0"] {
        assert!(
            image_bytes
                .windows(import_name.len())
                .any(|window| window == import_name),
            "missing import {import_name:?}"
        );
    }
}

#[test]
fn one_native_method_supports_distinct_buffer_sizes() {
    let image_bytes = build_windows_fixture("generic_native_buffer", "current_directory.exe");
    let import_name = b"GetCurrentDirectoryW\0";
    assert!(
        image_bytes
            .windows(import_name.len())
            .any(|window| window == import_name)
    );
}

#[test]
fn two_places_for_one_requirement_on_one_target_are_refused() {
    let stderr = check_default_product(
        "two-places",
        &format!(
            "    Build::bind_native::<|app|::Host::tick>(builder, windows_x86_64, {SLEEP});\n\
             \x20   Build::bind_native::<|app|::Host::tick>(builder, windows_x86_64, {OTHER});\n"
        ),
    )
    .expect_err("the invalid binding must be refused");
    assert!(
        stderr.contains(
            "conflicting native bindings for the same requirement, target and supplier precedence"
        ) && stderr.contains("build.omg:7:"),
        "{stderr}"
    );
}

/// The same two places for two targets do not conflict.
#[test]
fn one_requirement_may_be_found_in_a_different_place_on_each_target() {
    check_default_product(
        "two-targets",
        &format!(
            "    Build::bind_native::<|app|::Host::tick>(builder, windows_x86_64, {SLEEP});\n\
             \x20   Build::bind_native::<|app|::Host::tick>(builder, linux_x86_64, {OTHER});\n"
        ),
    )
    .expect("the package must compile with both native bindings");
}

#[test]
fn a_binding_that_names_no_requirement_is_refused() {
    let stderr = check_default_product(
        "no-requirement",
        &format!(
            "    Build::bind_native::<|app|::Host::missing>(builder, windows_x86_64, {SLEEP});\n"
        ),
    )
    .expect_err("the invalid binding must be refused");
    assert!(
        stderr.contains(
            "Product requirement `|app|::Host::missing` does not name one visible declaration"
        ) && stderr.contains("build.omg:6:"),
        "{stderr}"
    );
}

#[test]
fn a_requirement_the_package_binds_is_judged_though_nothing_calls_it() {
    let product = PRODUCT.replace(
        "machine tock() reaches none;",
        "machine tock() reaches none { }",
    );
    let stderr = check_product(
        "uncalled-binding",
        &product,
        &format!(
            "    Build::bind_native::<|app|::Host::tock>(builder, windows_x86_64, {OTHER});\n"
        ),
    )
    .expect_err("the invalid binding must be refused");
    assert!(stderr.contains(DEFAULT_BODY_REFUSAL), "{stderr}");
}

#[test]
fn a_dependency_binding_nothing_reaches_is_not_judged() {
    let stderr = check_with_bound_library("unreached-dependency-binding", "");
    assert!(!stderr.contains(DEFAULT_BODY_REFUSAL), "{stderr}");
}

#[test]
fn a_dependency_binding_the_program_reaches_is_judged() {
    let stderr = check_with_bound_library("reached-dependency-binding", "    |bound|::reads();\n");
    assert!(stderr.contains(DEFAULT_BODY_REFUSAL), "{stderr}");
}

#[test]
fn a_program_receives_the_system_packages_native_bindings() {
    let fixture_directory =
        project::workspace_fixture_directory("providers/run/default_console_provider_reached");
    omega_check(&fixture_directory, "linux_x86_64").expect("the console program must compile");
}

#[test]
fn windows_arm64_console_emits_with_its_authored_imports() {
    compile_windows_console("windows_arm64", 0xaa64);
}

#[test]
fn windows_console_emits_with_its_authored_imports() {
    let output_directory = compile_windows_console("windows_x86_64", 0x8664);
    if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        let compiled = project::assert_executable_exit(
            &output_directory.path().join(WINDOWS_CONSOLE),
            0,
            "windows console",
        );
        assert_eq!(compiled.stdout, b"K\n");
        let fixture_directory =
            project::workspace_fixture_directory("providers/run/default_console_provider_reached");
        let interpreted = project::omega(
            &fixture_directory,
            &[
                "run",
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
                "build.omg",
            ],
        );
        assert!(
            interpreted.status.success() && interpreted.stderr.is_empty(),
            "{interpreted:?}"
        );
        assert_eq!(interpreted.stdout, b"K\n");
    }
}

#[test]
fn uefi_hello_checks_with_console_and_boot_services_function_field_bindings() {
    let sample_directory = support::repository_root().join("samples/programs/uefi/uefi_hello");
    project::assert_omega_succeeds(
        &sample_directory,
        &["--check", "--target", "uefi_x86_64", "build.omg"],
    );
}
