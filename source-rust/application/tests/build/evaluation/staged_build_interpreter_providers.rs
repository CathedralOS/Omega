// End-to-end checks that a preparing Build's interpreter providers, private staging, and directory grants govern only its immediate successor before entry.

#[path = "../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

const METER_SERVICE: &str = r#"public boundary trait Meter {
    machine read() -> u32 reaches none;
}"#;

const METER_BACKINGS: &str = r#"use main.omg as api;
public Seventeen satisfies |api|::Meter {
    machine read() -> u32 reaches none { 17u32 }
}
public TwentyThree satisfies |api|::Meter {
    machine read() -> u32 reaches none { 23u32 }
}"#;

const PRODUCT_ENTRIES: &str = r#"public machine return_normally() {}
public machine trap() crashes? Trap { crash Trap; }"#;

const BUILD_INPUTS: &[&str] = &[
    "--build-input",
    "build.omg",
    "--build-input",
    "configure.omg",
    "--optional-build-input",
    "product.omg",
    "--optional-build-input",
    "main.omg",
    "--optional-build-input",
    "backings.omg",
    "build.omg",
];

#[derive(Clone, Copy)]
enum ProviderSource {
    Dependency, // Provider lives in a sibling `meter` package registered by stage 1.
    Local,      // Provider lives in the same `app` package as the staged Build.
}

enum ProductEntries {
    Separate, // Final product entry lives in `product.omg`, isolated from stage-1 Build imports.
    SharedWithBuild, // Final product entry is defined inside `configure.omg` to test Build-scope leakage refusal.
}

fn resolved_library_root() -> PathBuf {
    std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(project::library_root_directory)
}

fn format_diagnostics(diagnostics: &[diagnostics::Diagnostic]) -> String {
    diagnostics
        .iter()
        .map(|diagnostic| diagnostic.message.as_str())
        .collect::<Vec<_>>()
        .join("\n")
}

fn omega_with_library(working_directory: &Path, library_root: &Path, arguments: &[&str]) -> Output {
    project::omega_with_env(
        working_directory,
        arguments,
        &[("OMEGA_LIBRARY_ROOT", library_root.to_str().unwrap())],
    )
}

fn stage_meter_project(
    target_name: &str,
    provider_name: Option<&str>,
    provider_source: ProviderSource,
    before_read: &str,
    entries: ProductEntries,
) -> TemporaryDirectory {
    let scratch_directory = TemporaryDirectory::create("staged-build-providers", false).unwrap();
    let app_directory = scratch_directory.path().join("app");
    fs::create_dir(&app_directory).unwrap();
    let (meter_directory, import_root, dependency_import, registration) = match provider_source {
        ProviderSource::Local => (app_directory.clone(), "", "", ""),
        ProviderSource::Dependency => {
            let meter_directory = scratch_directory.path().join("meter");
            project::write(
                &meter_directory,
                &[(
                    "build.omg",
                    r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "meter" }; }"#,
                )],
            );
            (
                meter_directory,
                "{meter}/",
                "use {omega}/build/dependency.omg;\n",
                r#"let source: DependencyDescription = |dependency|::from_source(Source::Path { location: "../meter" });
    _ = Build::dependency(builder, source);"#,
            )
        }
    };
    project::write(
        &meter_directory,
        &[
            ("main.omg", METER_SERVICE),
            ("backings.omg", METER_BACKINGS),
        ],
    );

    let (provider_files, selection) = match provider_name {
        Some(name) => (
            format!("use {import_root}main.omg as api; use {import_root}backings.omg;"),
            format!(
                "Build::select_provider::<|api|::Meter, |backings|::{name}>(builder, interpreter);"
            ),
        ),
        None => (String::new(), String::new()),
    };
    let (product_import, qualifier, shared_entries) = match entries {
        ProductEntries::Separate => {
            project::write(&app_directory, &[("product.omg", PRODUCT_ENTRIES)]);
            ("use product.omg as entries;", "|entries|::", "")
        }
        ProductEntries::SharedWithBuild => ("", "", PRODUCT_ENTRIES),
    };
    let build_source = format!(
        r#"{dependency_import}{provider_files}
machine build(builder: @mutable BuildPlan) {{
    {registration}
    builder.product = BuildProduct::InterpretedBuild {{ entry: "configure.omg" }};
    {selection}
}}"#
    );
    let configure_source = format!(
        r#"use {import_root}main.omg as api;
{product_import}
machine build(builder: @mutable BuildPlan) {{
    {before_read}
    let observed: u32 = |api|::Meter::read();
    builder.product = BuildProduct::Application {{ name: "staged_provider" }};
    transition observed {{
        17u32 -> select_return(builder),
        23u32 -> select_trap(builder),
        _ -> reject(builder)
    }}
    machine select_return(builder: @mutable BuildPlan) {{ Build::bind(builder, {target_name}::ProgramEntry, {qualifier}return_normally); }}
    machine select_trap(builder: @mutable BuildPlan) {{ Build::bind(builder, {target_name}::ProgramEntry, {qualifier}trap); }}
    machine reject(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Unselected; }}
}}
{shared_entries}"#
    );
    project::write(
        &app_directory,
        &[
            ("build.omg", &build_source),
            ("configure.omg", &configure_source),
        ],
    );
    scratch_directory
}

fn run_meter_project(scratch_directory: &TemporaryDirectory) -> (Output, String) {
    let arguments = [&["run"][..], BUILD_INPUTS].concat();
    project::run_combined(&scratch_directory.path().join("app"), &arguments)
}

fn prepare_stock_filesystem(board_directory: &Path, system_library: &Path) {
    let source = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/authority/filesystem_authority.omg as authority;
machine build(plan: @mutable BuildPlan) {
    let allowed: [BoundaryServiceReference; 4] = [
        Build::service::<|authority|::FilesystemContentRead>(plan),
        Build::service::<|authority|::FilesystemContentWrite>(plan),
        Build::service::<|authority|::FilesystemMetadataMutation>(plan),
        Build::service::<|authority|::FilesystemNamespaceMutation>(plan)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Path { location: "SYSTEM_PATH" });
    _ = |dependency|::add(plan, system, @allowed[..]);
    plan.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}"#
    .replace("SYSTEM_PATH", &project::omega_path_literal(system_library));
    project::write(board_directory, &[("build.omg", &source)]);
}

#[test]
fn changing_only_the_interpreter_selection_changes_the_final_product() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    for provider_source in [ProviderSource::Dependency, ProviderSource::Local] {
        for (provider_name, expect_trap) in [("Seventeen", false), ("TwentyThree", true)] {
            let fixture = stage_meter_project(
                host_profile.target_name(),
                Some(provider_name),
                provider_source,
                "",
                ProductEntries::Separate,
            );
            let (output, report) = run_meter_project(&fixture);
            if expect_trap {
                assert_eq!(output.status.code(), Some(203), "{provider_name}: {report}");
                assert!(
                    String::from_utf8_lossy(&output.stderr).contains("Psi crash: Trap"),
                    "{provider_name}: {report}"
                );
            } else {
                assert!(
                    output.status.success() && output.stdout.is_empty() && output.stderr.is_empty(),
                    "{provider_name}: {report}"
                );
            }

            let compiled = project::build_and_run(&fixture.path().join("app"), BUILD_INPUTS);
            if expect_trap {
                let status =
                    project_build::observations::ProcessExitObservation::observe(&compiled.status);
                assert_eq!(
                    status.matches_crash_presentation(terminal_psi::CrashCause::Trap),
                    Some(true),
                    "{compiled:?}"
                );
            } else {
                assert!(compiled.status.success(), "{compiled:?}");
            }
        }
    }
}

#[test]
fn a_successor_with_an_unmapped_service_cannot_begin_execution() {
    let poison = "let fabricated: PackageBinding = PackageBinding {}; Build::validate(builder, @fabricated);";
    let unmapped_fixture = stage_meter_project(
        "linux_x86_64",
        None,
        ProviderSource::Dependency,
        poison,
        ProductEntries::Separate,
    );
    let (output, report) = run_meter_project(&unmapped_fixture);
    assert!(
        !output.status.success()
            && report
                .contains("before entry; no interpreter provider or host binding was supplied")
            && !report.contains("requires a PackageBinding this activation issued"),
        "{report}"
    );

    let admitted_fixture = stage_meter_project(
        "linux_x86_64",
        Some("Seventeen"),
        ProviderSource::Dependency,
        poison,
        ProductEntries::Separate,
    );
    let (output, report) = run_meter_project(&admitted_fixture);
    assert!(
        !output.status.success()
            && report.contains("requires a PackageBinding this activation issued"),
        "{report}"
    );
}

#[test]
fn the_selected_build_provider_must_have_its_imports_before_entry() {
    let broken_backings = format!(
        "use future.omg;\n{}",
        METER_BACKINGS.replace("17u32", "|future|::read()")
    );
    for (provider_name, expected_refusal) in [
        ("Seventeen", "no admitted logical file `future.omg`"),
        (
            "TwentyThree",
            "Build path must be a normalized relative path",
        ),
    ] {
        let fixture = stage_meter_project(
            "linux_x86_64",
            Some(provider_name),
            ProviderSource::Local,
            r#"_ = Build::source_path(builder, "../entered");"#,
            ProductEntries::Separate,
        );
        project::write(fixture.path(), &[("app/backings.omg", &broken_backings)]);
        let (output, report) = run_meter_project(&fixture);
        assert!(
            !output.status.success() && report.contains(expected_refusal),
            "{provider_name}: {report}"
        );
    }
}

#[test]
fn a_shared_product_entry_cannot_use_the_builds_meter_dependency() {
    let fixture = stage_meter_project(
        "linux_x86_64",
        Some("Seventeen"),
        ProviderSource::Dependency,
        "",
        ProductEntries::SharedWithBuild,
    );
    let (output, report) = run_meter_project(&fixture);
    assert!(
        !output.status.success()
            && report.contains("dependency `meter` is unavailable in the product scope")
            && report.contains("configure.omg:1:5"),
        "{report}"
    );
}

#[test]
fn sandbox_standard_output_and_system_editor_guide() {
    use package_manager::project::{
        DiagnosticSinkGrant, ProjectInput, RootBuildInputs, open_products,
    };
    use target::TargetProfile;

    let Some(host_profile) = TargetProfile::host_if_supported() else {
        return;
    };
    let repository_root = project::repository_root();
    package_compilation::toolchain_library::configure(&project::library_root_directory()).unwrap();
    let scratch_directory = TemporaryDirectory::create("stock-successor-console", false).unwrap();
    let editor_directory = scratch_directory.path().join("editor");
    fs::create_dir_all(&editor_directory).unwrap();
    let guide_text =
        fs::read_to_string(repository_root.join("wiki/language_guide/packages.md")).unwrap();
    let (_, guide_section) = guide_text
        .split_once("## Using the same console in a Build and an application")
        .expect("the packages guide contains the staged editor");
    for filename in ["build.omg", "build_0.omg", "generated.omg", "main.omg"] {
        let opening = format!("```omega\n// {filename}");
        let (_, example) = guide_section
            .split_once(&opening)
            .expect("the guide names its source file");
        let (_, source_body) = example.split_once('\n').unwrap();
        let (source_body, _) = source_body.split_once("\n```").unwrap();
        let source_text = if filename == "build_0.omg" {
            source_body.replace(
                "linux_x86_64::ProgramEntry",
                &format!("{}::ProgramEntry", host_profile.target_name()),
            )
        } else {
            source_body.to_owned()
        };
        project::write(&editor_directory, &[(filename, &source_text)]);
    }

    let output_directory = scratch_directory.path().join("outputs");
    fs::create_dir(&output_directory).unwrap();
    let product = package_manager::project::open_product(
        &editor_directory.join("build.omg"),
        host_profile,
        true,
        &output_directory,
        None,
    )
    .expect("run the staged guide under the package driver");
    assert_eq!(product.evaluated().preparations.len(), 1);
    let summary = product
        .evaluated()
        .configuration
        .observation_summary
        .as_ref()
        .unwrap();
    assert_eq!(summary.build_log(), b"configuring editor\n");

    let plan = product.product_stage(&[host_profile]).unwrap();
    let program = plan.program(host_profile, Vec::new()).unwrap();
    let compiler::Artifact::Native(native_output) = compiler::compile(
        compiler::CompileRequest::Native {
            program,
            entry_memory: &[],
        },
        Default::default(),
    )
    .expect("compile the editor using the stock native provider")
    .artifact
    else {
        panic!("expected a native application");
    };
    let executable_path = scratch_directory.path().join(if cfg!(windows) {
        "editor.exe"
    } else {
        "editor-bin"
    });
    let artifact = native_output.retained_native_artifact().unwrap();
    fs::write(&executable_path, &artifact.image().output().bytes).unwrap();
    platform_custody::file_publication::make_executable(&executable_path).unwrap();
    let execution = project::assert_executable_exit(&executable_path, 0, "editor binary");
    assert_eq!(execution.stdout, b"editor started\n");

    // Pre-entry negative cases: poison build_0.omg before its announce call so
    // any entry into build_0.omg would report the fabricated PackageBinding.
    let original_build = fs::read_to_string(editor_directory.join("build.omg")).unwrap();
    let original_stage = fs::read_to_string(editor_directory.join("build_0.omg")).unwrap();
    let poisoned_stage = original_stage.replace(
        "|generated|::announce(\"configuring editor\");",
        "let fabricated: PackageBinding = PackageBinding {};\n    Build::validate(build, @fabricated);\n    |generated|::announce(\"configuring editor\");",
    );
    assert_ne!(poisoned_stage, original_stage);
    project::write(&editor_directory, &[("build_0.omg", &poisoned_stage)]);

    // Negative 1: retain InterpreterConsole, withhold the diagnostic sink.
    let withheld_directory = scratch_directory.path().join("withheld");
    fs::create_dir(&withheld_directory).unwrap();
    let withheld_diagnostics = open_products(
        ProjectInput::Staged(&editor_directory.join("build.omg")),
        &[host_profile],
        true,
        false,
        &withheld_directory,
        RootBuildInputs {
            diagnostic_sink: DiagnosticSinkGrant::Withheld,
            ..Default::default()
        },
    )
    .err()
    .expect("withholding the diagnostic sink must fail before build_0.omg enters");
    let withheld_report = format_diagnostics(&withheld_diagnostics);
    assert!(
        withheld_report.contains("before entry")
            && withheld_report.contains("StandardOutput diagnostic sink")
            && !withheld_report.contains("requires a PackageBinding this activation issued"),
        "{withheld_report}"
    );

    // Negative 2: remove interpreter provider supply for Console altogether.
    let without_provider = original_build.replace(
        "Build::select_provider::<|console|::Console, |console|::InterpreterConsole>(\n        build, interpreter\n    );",
        "",
    );
    assert_ne!(without_provider, original_build);
    project::write(&editor_directory, &[("build.omg", &without_provider)]);
    let missing_directory = scratch_directory.path().join("missing-provider");
    fs::create_dir(&missing_directory).unwrap();
    let missing_diagnostics = package_manager::project::open_product(
        &editor_directory.join("build.omg"),
        host_profile,
        true,
        &missing_directory,
        None,
    )
    .err()
    .expect("omitting the interpreter provider must fail before build_0.omg enters");
    let missing_report = format_diagnostics(&missing_diagnostics);
    assert!(
        missing_report
            .contains("before entry; no interpreter provider or host binding was supplied")
            && !missing_report.contains("requires a PackageBinding this activation issued"),
        "{missing_report}"
    );
}

#[test]
fn a_returned_dependency_reads_only_its_own_captured_package() {
    let scratch_directory = project::stage(
        "board-filesystem",
        &[
            (
                "app/build.omg",
                r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    let board: DependencyDescription = |dependency|::from_source(Source::Path { location: "../board" });
    _ = |dependency|::add(plan, board);
    plan.product = BuildProduct::Package { name: "firmware" };
}"#,
            ),
            (
                "board/configure.omg",
                r#"use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;
machine build(plan: @mutable BuildPlan) blocks? {
    mutable bytes: [u8; 1] = [0u8];
    let loaded: |files|::IoResult = blocks? |files|::Filesystem::read_all("board.cfg" as + |paths|::Path, @mutable bytes[..], 1u64);
    transition loaded {
        |files|::IoResult::Ok { count } -> choose(plan, bytes[0], count),
        |files|::IoResult::Error { kind } -> refused(plan, kind)
    }
    machine choose(plan: @mutable BuildPlan, byte: u8, count: u64) {
        transition count == 1u64 && byte == 82u8 {
            true -> rover(plan),
            false -> wrong(plan)
        }
    }
    machine rover(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "board" };
    }
    machine refused(plan: @mutable BuildPlan, error: |files|::ErrorKind) {
        transition error {
            |files|::ErrorKind::NotFound -> missing(plan),
            _ -> wrong(plan)
        }
    }
    machine missing(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::InterpretedBuild { entry: "board-input-was-absent.omg" };
    }
    machine wrong(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::InterpretedBuild { entry: "unexpected-board-read.omg" };
    }
}"#,
            ),
            ("app/board.cfg", "P"),
            ("board/board.cfg", "R"),
        ],
    );
    let app_directory = scratch_directory.path().join("app");
    let board_directory = scratch_directory.path().join("board");
    let library_root = resolved_library_root();
    let system_library = library_root.join("system");
    let check_app = || {
        omega_with_library(
            &app_directory,
            &library_root,
            &[
                "--check",
                "--build-input",
                "build.omg",
                "--build-input",
                "board.cfg",
                "build.omg",
            ],
        )
    };
    prepare_stock_filesystem(&board_directory, &system_library);
    project::assert_output_succeeds(&check_app(), "captured board config");

    fs::remove_file(board_directory.join("board.cfg")).unwrap();
    project::assert_output_refused(
        &check_app(),
        &["board-input-was-absent.omg"],
        "missing board config",
    );

    let copied_system = scratch_directory.path().join("another-system");
    fs::create_dir_all(copied_system.join("filesystem")).unwrap();
    for relative_path in [
        "filesystem/filesystem.omg",
        "filesystem/filesystem_host.omg",
    ] {
        fs::copy(
            system_library.join(relative_path),
            copied_system.join(relative_path),
        )
        .unwrap();
    }
    project::write(
        &copied_system,
        &[(
            "build.omg",
            r#"machine build(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "system" };
    }"#,
        )],
    );
    prepare_stock_filesystem(&board_directory, &copied_system);
    project::assert_output_refused(
        &check_app(),
        &["no interpreter provider or host binding was supplied"],
        "unprivileged copied system",
    );
}

#[test]
fn a_generator_writes_an_ordinary_file_in_its_own_private_staging() {
    let scratch_directory = TemporaryDirectory::create("generator-filesystem", false).unwrap();
    let project_root = scratch_directory.path();
    let library_root = resolved_library_root();
    prepare_stock_filesystem(project_root, &library_root.join("system"));
    project::write(
        project_root,
        &[(
            "configure.omg",
            r#"use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;
machine build(plan: @mutable BuildPlan) blocks? terminates? {
    let written: |files|::UnitResult = blocks? |files|::Filesystem::write_all(
        "generated.omg" as + |paths|::Path, "public machine answer() -> u32 { 17u32 }");
    let protected: |files|::UnitResult = blocks? |files|::Filesystem::write_all(
        "configure.omg" as + |paths|::Path, "replaced");
    mutable first: [u8; 1] = [0u8];
    let loaded: |files|::IoResult = blocks? |files|::Filesystem::read_all(
        "generated.omg" as + |paths|::Path, @mutable first[..], 1u64);
    transition written {
        |files|::UnitResult::Ok -> check_protection(plan, protected, loaded, first[0]),
        |files|::UnitResult::Error { kind } -> failed(plan)
    }
    machine check_protection(plan: @mutable BuildPlan, protected: |files|::UnitResult, loaded: |files|::IoResult, first: u8) {
        transition protected {
            |files|::UnitResult::Error { kind } -> check_error(plan, kind, loaded, first),
            |files|::UnitResult::Ok -> failed(plan)
        }
    }
    machine check_error(plan: @mutable BuildPlan, kind: |files|::ErrorKind, loaded: |files|::IoResult, first: u8) {
        transition kind {
            |files|::ErrorKind::PermissionDenied -> check_read(plan, loaded, first),
            _ -> failed(plan)
        }
    }
    machine check_read(plan: @mutable BuildPlan, loaded: |files|::IoResult, first: u8) {
        transition loaded {
            |files|::IoResult::Ok { count } -> check_byte(plan, count, first),
            |files|::IoResult::Error { kind } -> failed(plan)
        }
    }
    machine check_byte(plan: @mutable BuildPlan, count: u64, first: u8) {
        transition count == 1u64 && first == 112u8 {
            true -> publish(plan),
            false -> failed(plan)
        }
    }
    machine publish(plan: @mutable BuildPlan) {
        let need: RequiredOutput = Build::require_artifact(plan, "generated.omg");
        let generated: BuildPath = Build::output_path(plan, "generated.omg");
        let completed: OutputCompletion = Build::complete_artifact(plan, need, generated);
        transition completed {
            OutputCompletion::Sealed { receipt } -> done(plan),
            OutputCompletion::Retry { obligation, file } -> refuse(plan, obligation)
        }
    }
    machine done(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "generator" }; }
    machine refuse(plan: @mutable BuildPlan, need: RequiredOutput) {
        Build::fail_artifact(plan, need, "generated file was not sealed");
    }
    machine failed(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::InterpretedBuild { entry: "generator-write-failed.omg" };
    }
}"#,
        )],
    );
    let output = omega_with_library(project_root, &library_root, &["build", "build.omg"]);
    let report = project::assert_output_succeeds(&output, "generator private staging");
    let published_root = report
        .lines()
        .find_map(|line| line.strip_prefix("published completed build outputs to "))
        .unwrap_or_else(|| panic!("missing generator output: {report}"));
    assert_eq!(
        fs::read(Path::new(published_root).join("files/generated.omg")).unwrap(),
        b"public machine answer() -> u32 { 17u32 }"
    );
    assert!(!project_root.join("generated.omg").exists());
}

#[test]
fn a_returned_directory_supplies_the_successor_entry_import_and_runtime_file() {
    let scratch_directory =
        TemporaryDirectory::create("generated-successor-package", false).unwrap();
    let project_root = scratch_directory.path();
    let library_root = resolved_library_root();
    prepare_stock_filesystem(project_root, &library_root.join("system"));

    let entry_source = r#"use {omega}/build/filesystem.omg as fs;
use policy.omg;
machine build(plan: @mutable BuildPlan) blocks? {
    mutable bytes: [u8; 1] = [0u8];
    let loaded: |fs|::IoResult = blocks? |fs|::read_all("settings.dat", @mutable bytes[..], 1u64);
    mutable imported_bytes: [u8; 1] = [0u8];
    let imported_loaded: |fs|::IoResult = blocks? |fs|::read_all("policy.omg", @mutable imported_bytes[..], 1u64);
    transition loaded {
        |fs|::IoResult::Ok { count } -> check_imported(plan, count, bytes[0], imported_loaded, imported_bytes[0]),
        |fs|::IoResult::Error { kind } -> fail(plan)
    }
    machine check_imported(plan: @mutable BuildPlan, first_count: u64, byte: u8, imported_loaded: |fs|::IoResult, imported_byte: u8) {
        transition imported_loaded {
            |fs|::IoResult::Ok { count } -> finish(plan, first_count, byte, count, imported_byte),
            |fs|::IoResult::Error { kind } -> fail(plan)
        }
    }
    machine finish(plan: @mutable BuildPlan, count: u64, byte: u8, imported_count: u64, imported_byte: u8) {
        match count == 1u64 && |policy|::valid(byte) && imported_count == 1u64 && imported_byte == 112u8 {
            true -> ok(plan),
            false -> fail(plan)
        };
    }
    machine ok(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "generated_board" }; }
    machine fail(plan: @mutable BuildPlan) { plan.product = BuildProduct::InterpretedBuild { entry: "wrong-settings.omg" }; }
}"#;
    let generator_source = r#"use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;
machine build(plan: @mutable BuildPlan) blocks? terminates? {
    _ = blocks? |files|::Filesystem::create_dir("generated" as + |paths|::Path);
    _ = blocks? |files|::Filesystem::write_all("sibling.omg" as + |paths|::Path,
        "public machine valid(value: u8) -> bool8 { true }");
    _ = blocks? |files|::Filesystem::write_all("generated/next.omg" as + |paths|::Path,
        "machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::InterpretedBuild { entry: \"final.omg\" }; }");
    _ = blocks? |files|::Filesystem::write_all("generated/final.omg" as + |paths|::Path, "ENTRY");
    _ = blocks? |files|::Filesystem::write_all("generated/policy.omg" as + |paths|::Path,
        "public machine valid(value: u8) -> bool8 { value == 82u8 }");
    _ = blocks? |files|::Filesystem::write_all("generated/settings.dat" as + |paths|::Path, "R");
    SELECT
    plan.product = BuildProduct::InterpretedBuild { entry: "next.omg" };
}"#
    .replace("ENTRY", &entry_source.escape_default().to_string());
    project::write(
        project_root,
        &[(
            "parent_only.omg",
            "public machine valid(value: u8) -> bool8 { false }",
        )],
    );
    let run_generator = |generator_text: &str, select_statement: &str| {
        project::write(
            project_root,
            &[(
                "configure.omg",
                &generator_text.replace("SELECT", select_statement),
            )],
        );
        omega_with_library(project_root, &library_root, &["build", "build.omg"])
    };
    let select_generated = r#"let generated: BuildPath = Build::output_path(plan, "generated");
    plan.package_root = BuildPackageRoot::Directory { path: generated };"#;
    project::assert_output_succeeds(
        &run_generator(&generator_source, select_generated),
        "generated successor package",
    );
    for private_name in ["generated", "sibling.omg"] {
        assert!(
            !project_root.join(private_name).exists(),
            "{private_name} escaped private staging"
        );
    }

    for (case_name, source_text, select_stmt, expected_fragment) in [
        ("missing-root", generator_source.clone(), "", "next.omg"),
        (
            "parent-only-import",
            generator_source.replace("use policy.omg;", "use parent_only.omg as policy;"),
            select_generated,
            "parent_only.omg",
        ),
        (
            "sibling-import",
            generator_source.replace("use policy.omg;", "use sibling.omg as policy;"),
            select_generated,
            "sibling.omg",
        ),
        (
            "unissued-path",
            generator_source,
            "plan.package_root = BuildPackageRoot::Directory { path: BuildPath {} };",
            "issued",
        ),
    ] {
        project::assert_output_refused(
            &run_generator(&source_text, select_stmt),
            &[expected_fragment],
            case_name,
        );
    }
}

#[test]
fn successor_runtime_directories_are_narrowed_and_end_at_the_next_build() {
    let scratch_directory = project::stage(
        "successor-runtime-directories",
        &[
            ("package/sdk/headers/input", "R"),
            ("package/sdk/secret", "S"),
        ],
    );
    let package_directory = scratch_directory.path().join("package");
    let library_root = resolved_library_root();
    prepare_stock_filesystem(&package_directory, &library_root.join("system"));
    let preparing_build = fs::read_to_string(package_directory.join("build.omg")).unwrap();
    let choose_mounts = r#"let headers: BuildPath = Build::source_path(plan, "sdk/headers");
    let out: BuildPath = Build::output_path(plan, "");
    plan.directories = Build::map_readonly(plan.directories, headers, "/sdk");
    plan.directories = Build::map_readwrite(plan.directories, out, "/out");"#;
    project::write(
        &package_directory,
        &[(
            "build.omg",
            &preparing_build.replace(
                "    plan.product",
                &format!("{choose_mounts}\n    plan.product"),
            ),
        )],
    );

    let imports = "use {system}/filesystem/filesystem.omg as files;\nuse {system}/filesystem/filesystem_host.omg as paths;\n";
    let helper_definitions = r#"
machine failed() crashes? Trap { crash Trap; }
machine passed() {}
machine expect(value: bool8) crashes? Trap { transition value { true -> passed(), false -> failed() } }
machine expect_byte(result: |files|::IoResult, actual: u8, expected: u8) crashes? Trap {
    transition result { |files|::IoResult::Ok { count } -> expect(count == 1u64 && actual == expected), _ -> failed() }
}
machine expect_denied(kind: |files|::ErrorKind) crashes? Trap {
    transition kind { |files|::ErrorKind::PermissionDenied -> passed(), _ -> failed() }
}
machine expect_write_denied(result: |files|::UnitResult) crashes? Trap {
    transition result { |files|::UnitResult::Error { kind } -> expect_denied(kind), _ -> failed() }
}
machine expect_write(result: |files|::UnitResult) crashes? Trap {
    transition result { |files|::UnitResult::Ok -> passed(), _ -> failed() }
}
machine expect_missing(result: |files|::IoResult) crashes? Trap {
    transition result { |files|::IoResult::Error { kind } -> expect_missing_kind(kind), _ -> failed() }
}
machine expect_missing_kind(kind: |files|::ErrorKind) crashes? Trap {
    transition kind { |files|::ErrorKind::NotFound -> passed(), _ -> failed() }
}
"#;
    let checks = r#"
    mutable byte: [u8; 1] = [0u8];
    let read: |files|::IoResult = blocks? |files|::Filesystem::read_all("/sdk/input" as + |paths|::Path, @mutable byte[..], 1u64);
    expect_byte(read, byte[0], 82u8);
    let sibling: |files|::IoResult = blocks? |files|::Filesystem::read_all("/sdk/secret" as + |paths|::Path, @mutable byte[..], 1u64);
    expect_missing(sibling);
    let refused: |files|::UnitResult = blocks? |files|::Filesystem::write_all("/sdk/input" as + |paths|::Path, "X");
    expect_write_denied(refused);
    let written: |files|::UnitResult = blocks? |files|::Filesystem::write_all("/out/test" as + |paths|::Path, "W");
    expect_write(written);
    let copied: |files|::IoResult = blocks? |files|::Filesystem::read_all("/out/test" as + |paths|::Path, @mutable byte[..], 1u64);
    expect_byte(copied, byte[0], 87u8);
    let scratch: |files|::UnitResult = blocks? |files|::Filesystem::write_all("stage2_scratch.txt" as + |paths|::Path, "S");
    expect_write(scratch);
"#;
    let next_template = preparing_build
        .replace(
            "machine build(plan: @mutable BuildPlan) {",
            "machine build(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {",
        )
        .replace(
            "    plan.product",
            &format!("{checks}\n    DIRECTORIES\n    plan.product"),
        )
        .replace("configure.omg", "last.omg");
    let last_source = format!(
        "{imports}{}",
        r#"machine build(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {
    mutable bytes: [u8; 1] = [0u8];
    let sdk_missing: |files|::IoResult = blocks? |files|::Filesystem::read_all("/sdk/input" as + |paths|::Path, @mutable bytes[..], 1u64);
    transition sdk_missing { |files|::IoResult::Error { kind } -> blocks? check_sdk_denied(plan, kind), _ -> failed() }
}
machine check_sdk_denied(plan: @mutable BuildPlan, kind: |files|::ErrorKind) blocks? crashes? Trap terminates? {
    transition kind { |files|::ErrorKind::PermissionDenied -> blocks? check_out(plan), _ -> failed() }
}
machine check_out(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {
    mutable bytes: [u8; 1] = [0u8];
    let missing: |files|::IoResult = blocks? |files|::Filesystem::read_all("/out/test" as + |paths|::Path, @mutable bytes[..], 1u64);
    transition missing { |files|::IoResult::Error { kind } -> blocks? check_out_denied(plan, kind), _ -> failed() }
}
machine check_out_denied(plan: @mutable BuildPlan, kind: |files|::ErrorKind) blocks? crashes? Trap terminates? {
    transition kind { |files|::ErrorKind::PermissionDenied -> blocks? check_prior_scratch(plan), _ -> failed() }
}
machine check_prior_scratch(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {
    mutable bytes: [u8; 1] = [0u8];
    let prior: |files|::IoResult = blocks? |files|::Filesystem::read_all("stage2_scratch.txt" as + |paths|::Path, @mutable bytes[..], 1u64);
    transition prior { |files|::IoResult::Error { kind } -> blocks? check_prior_missing(plan, kind), _ -> failed() }
}
machine check_prior_missing(plan: @mutable BuildPlan, kind: |files|::ErrorKind) blocks? crashes? Trap terminates? {
    transition kind { |files|::ErrorKind::NotFound -> blocks? check_fresh_scratch(plan), _ -> failed() }
}
machine check_fresh_scratch(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {
    let written: |files|::UnitResult = blocks? |files|::Filesystem::write_all("stage3_scratch.txt" as + |paths|::Path, "F");
    transition written { |files|::UnitResult::Ok -> blocks? read_fresh_scratch(plan), _ -> failed() }
}
machine read_fresh_scratch(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {
    mutable bytes: [u8; 1] = [0u8];
    let read: |files|::IoResult = blocks? |files|::Filesystem::read_all("stage3_scratch.txt" as + |paths|::Path, @mutable bytes[..], 1u64);
    transition read { |files|::IoResult::Ok { count } -> check_fresh_byte(plan, count, bytes[0]), _ -> failed() }
}
machine check_fresh_byte(plan: @mutable BuildPlan, count: u64, byte: u8) crashes? Trap {
    match count == 1u64 && byte == 70u8 {
        true -> { plan.product = BuildProduct::Package { name: "checked_directories" }; },
        false -> failed()
    };
}
machine failed() crashes? Trap { crash Trap; }"#
    );
    project::write(&package_directory, &[("last.omg", &last_source)]);
    let check_args = [
        "--check",
        "--build-input",
        "build.omg",
        "--build-input",
        "configure.omg",
        "--build-input",
        "last.omg",
        "--build-input",
        "sdk",
        "build.omg",
    ];
    for directories_statement in ["", "plan.directories = BuildDirectories {};"] {
        project::write(
            &package_directory,
            &[(
                "configure.omg",
                &format!(
                    "{imports}{}{helper_definitions}",
                    next_template.replace("DIRECTORIES", directories_statement)
                ),
            )],
        );
        project::assert_omega_succeeds(&package_directory, &check_args);
        assert_eq!(
            fs::read(package_directory.join("sdk/headers/input")).unwrap(),
            b"R"
        );
        for scratch_file in ["test", "stage2_scratch.txt", "stage3_scratch.txt"] {
            assert!(!package_directory.join(scratch_file).exists());
        }
    }

    for (selection, expected_fragment) in [
        (
            choose_mounts.replace("map_readonly", "map_readwrite"),
            "cannot be delegated read-write",
        ),
        (
            choose_mounts.replace("\"/out\"", "\"/sdk\""),
            "duplicate guest directory",
        ),
        (
            choose_mounts.replace("sdk/headers", "sdk/headers/input"),
            "directory",
        ),
    ] {
        project::write(
            &package_directory,
            &[(
                "build.omg",
                &preparing_build.replace(
                    "    plan.product",
                    &format!("{selection}\n    plan.product"),
                ),
            )],
        );
        project::assert_omega_refused(&package_directory, &check_args, &[expected_fragment]);
    }
}

#[test]
fn explicitly_forwarding_a_runtime_subtree_keeps_its_shadowing_readonly_mount() {
    let scratch_directory = project::stage(
        "forward-runtime-directories",
        &[
            ("incoming/team/private/key", "H"),
            ("private/key", "R"),
            (
                "package/configure.omg",
                r#"use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;
machine build(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {
    mutable byte: [u8; 1] = [0u8];
    let read: |files|::IoResult = blocks? |files|::Filesystem::read_all("/team/private/key" as + |paths|::Path, @mutable byte[..], 1u64);
    transition read { |files|::IoResult::Ok { count } -> blocks? check_value(plan, count, byte[0]), _ -> failed() }
}
machine check_value(plan: @mutable BuildPlan, count: u64, value: u8) blocks? crashes? Trap terminates? {
    transition count == 1u64 && value == 82u8 { true -> blocks? try_shadow(plan), false -> failed() }
}
machine try_shadow(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {
    let result: |files|::UnitResult = blocks? |files|::Filesystem::write_all("/team/private/key" as + |paths|::Path, "X");
    transition result { |files|::UnitResult::Error { kind } -> blocks? check_denied(plan, kind), _ -> failed() }
}
machine check_denied(plan: @mutable BuildPlan, kind: |files|::ErrorKind) blocks? crashes? Trap terminates? {
    transition kind { |files|::ErrorKind::PermissionDenied -> blocks? try_writable(plan), _ -> failed() }
}
machine try_writable(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {
    let result: |files|::UnitResult = blocks? |files|::Filesystem::write_all("/team/result" as + |paths|::Path, "W");
    match result { |files|::UnitResult::Ok -> { plan.product = BuildProduct::Package { name: "forwarded" }; }, _ -> failed() };
}
machine failed() crashes? Trap { crash Trap; }
"#,
            ),
        ],
    );
    let package_directory = scratch_directory.path().join("package");
    let incoming_directory = scratch_directory.path().join("incoming");
    let private_directory = scratch_directory.path().join("private");

    prepare_stock_filesystem(&package_directory, &resolved_library_root().join("system"));
    let preparing_build = fs::read_to_string(package_directory.join("build.omg")).unwrap();
    let select_forward = |source_path: &str| {
        project::write(
            &package_directory,
            &[(
                "build.omg",
                &preparing_build.replace(
                    "    plan.product",
                    &format!(
                        "    plan.directories = Build::forward_readwrite(plan.directories, \"{source_path}\", \"/team\");\n    plan.product"
                    ),
                ),
            )],
        );
    };
    let rw_mapping = format!("{}::/incoming", incoming_directory.display());
    let ro_mapping = format!("{}::/incoming/team/private", private_directory.display());
    let check_args = [
        "--check",
        "--build-directories-readwrite",
        &rw_mapping,
        "--build-directories-readonly",
        &ro_mapping,
        "build.omg",
    ];
    select_forward("/incoming/team");
    project::assert_omega_succeeds(&package_directory, &check_args);
    assert_eq!(
        fs::read(incoming_directory.join("team/result")).unwrap(),
        b"W"
    );
    assert_eq!(
        fs::read(incoming_directory.join("team/private/key")).unwrap(),
        b"H"
    );
    assert_eq!(fs::read(private_directory.join("key")).unwrap(), b"R");
    assert!(!incoming_directory.join("result").exists());
    for forbidden_path in ["/incoming/team/private", "/not-granted"] {
        select_forward(forbidden_path);
        project::assert_omega_refused(
            &package_directory,
            &check_args,
            &["cannot forward directory"],
        );
    }
}

#[test]
fn concurrent_children_read_same_path_from_different_views() {
    use package_compilation::BuildSnapshotRequest;
    use package_manager::project::{ProjectInput, RootBuildInputs, open_products};
    use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMappings};
    use std::sync::Barrier;
    use target::TargetProfile;

    let Some(host_profile) = TargetProfile::host_if_supported() else {
        return;
    };
    let library_root = resolved_library_root();
    package_compilation::toolchain_library::configure(&library_root).unwrap();

    let scratch_directory = project::stage(
        "concurrent-child-views",
        &[
            ("dir_a/tag.txt", "A"),
            ("dir_b/tag.txt", "B"),
            (
                "child/configure.omg",
                r#"use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;
machine build(plan: @mutable BuildPlan) blocks? terminates? {
    mutable byte: [u8; 1] = [0u8];
    let loaded: |files|::IoResult = blocks? |files|::Filesystem::read_all(
        "/view/tag.txt" as + |paths|::Path, @mutable byte[..], 1u64);
    transition loaded {
        |files|::IoResult::Ok { count } -> choose(plan, count, byte[0]),
        |files|::IoResult::Error { kind } -> refused(plan, kind)
    }
    machine choose(plan: @mutable BuildPlan, count: u64, value: u8) {
        transition count == 1u64 && value == 65u8 {
            true -> view_a(plan),
            false -> check_b(plan, count, value)
        }
    }
    machine check_b(plan: @mutable BuildPlan, count: u64, value: u8) {
        transition count == 1u64 && value == 66u8 {
            true -> view_b(plan),
            false -> unexpected(plan)
        }
    }
    machine refused(plan: @mutable BuildPlan, kind: |files|::ErrorKind) {
        transition kind {
            |files|::ErrorKind::PermissionDenied -> denied(plan),
            _ -> unexpected(plan)
        }
    }
    machine view_a(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "view_a" }; }
    machine view_b(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "view_b" }; }
    machine denied(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "denied" }; }
    machine unexpected(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::InterpretedBuild { entry: "unexpected-view-byte.omg" };
    }
}"#,
            ),
            (
                "parent/build.omg",
                r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    let opts: DependencyOptions = |dependency|::remap_directory(plan, DependencyOptions {}, "/input", "/view");
    _ = Build::dependency(plan, Source::Path { location: "../child" }, opts);
    plan.product = BuildProduct::Package { name: "parent" };
}"#,
            ),
        ],
    );
    let root = scratch_directory.path();
    let dir_a = root.join("dir_a");
    let dir_b = root.join("dir_b");
    let child_directory = root.join("child");
    let parent_directory = root.join("parent");

    prepare_stock_filesystem(&child_directory, &library_root.join("system"));
    let child_stage1 = fs::read_to_string(child_directory.join("build.omg")).unwrap();
    project::write(
        &child_directory,
        &[(
            "build.omg",
            &child_stage1.replace(
                "    plan.product",
                "    plan.directories = Build::forward_readonly(plan.directories, \"/view\", \"/view\");\n    plan.product",
            ),
        )],
    );

    let run_parent = |grant_directory: &Path, output_directory: &Path| -> String {
        let mut mappings = DirectoryMappings::default();
        mappings
            .grant(grant_directory, "/input", DirectoryAccess::ReadOnly)
            .unwrap();
        let products = open_products(
            ProjectInput::Staged(&parent_directory.join("build.omg")),
            &[host_profile],
            true,
            false,
            output_directory,
            RootBuildInputs {
                snapshot: Some(
                    BuildSnapshotRequest::for_activation(false).with_directories(mappings),
                ),
                ..Default::default()
            },
        )
        .unwrap();
        let inputs = products
            .select(host_profile)
            .unwrap()
            .package_inputs()
            .unwrap();
        let names: Vec<_> = inputs
            .dependency_build_handoffs()
            .map(|row| inputs.package_name(row.package()).unwrap().to_owned())
            .collect();
        assert_eq!(names.len(), 1, "expected one child handoff, got {names:?}");
        names.into_iter().next().unwrap()
    };

    for round in 0..3 {
        let barrier = Barrier::new(2);
        let output_a = root.join(format!("out-a-{round}"));
        let output_b = root.join(format!("out-b-{round}"));
        let (seen_a, seen_b) = std::thread::scope(|scope| {
            let left = scope.spawn(|| {
                barrier.wait();
                run_parent(&dir_a, &output_a)
            });
            let right = scope.spawn(|| {
                barrier.wait();
                run_parent(&dir_b, &output_b)
            });
            (left.join().unwrap(), right.join().unwrap())
        });
        assert_eq!(
            seen_a, "view_a",
            "round {round}: child A must observe only dir_a"
        );
        assert_eq!(
            seen_b, "view_b",
            "round {round}: child B must observe only dir_b"
        );
    }

    // Negative control: running child directly without a /view grant cannot forward /view.
    let ungranted_diagnostics = open_products(
        ProjectInput::Staged(&child_directory.join("build.omg")),
        &[host_profile],
        true,
        false,
        &root.join("out-ungranted"),
        RootBuildInputs {
            snapshot: Some(BuildSnapshotRequest::for_activation(false)),
            ..Default::default()
        },
    )
    .err()
    .expect("ungranted child must not see either concurrent view");
    let ungranted_report = format_diagnostics(&ungranted_diagnostics);
    assert!(
        ungranted_report.contains("cannot forward directory"),
        "{ungranted_report}"
    );
}

#[test]
fn missing_host_binding_rejects_before_first_observable_write() {
    use package_compilation::BuildSnapshotRequest;
    use package_compilation::build_declarations::{BuildDependencySource, ProjectName};
    use package_manager::project::{
        BuildLibraryRequest, DiagnosticSinkGrant, ProjectInput, RootBuildInputs, open_products,
    };
    use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMappings};
    use semantic_vocabulary::dependency_reach::DependencyReach;
    use target::TargetProfile;

    let Some(host_profile) = TargetProfile::host_if_supported() else {
        return;
    };
    let library_root = resolved_library_root();
    package_compilation::toolchain_library::configure(&library_root).unwrap();

    let system_library_request = BuildLibraryRequest {
        alias: ProjectName::parse("system").unwrap(),
        source: BuildDependencySource::Path(library_root.join("system").to_str().unwrap().into()),
        max_reach: DependencyReach::from_checked_services(
            [
                "FilesystemContentRead",
                "FilesystemContentWrite",
                "FilesystemMetadataMutation",
                "FilesystemNamespaceMutation",
            ]
            .map(|service_name| {
                format!(
                    r"trait-application(declaration(nominal\(toolchain-owner\,path\({service_name}\)\)),arguments(),lifetimes())"
                )
            }),
        ),
    };

    let scratch_directory = project::stage(
        "missing-binding-before-write",
        &[
            (
                "unbound_lib/build.omg",
                r#"machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "unbound_lib" }; }"#,
            ),
            (
                "unbound_lib/api.omg",
                "public boundary trait Unbound { machine ping() reaches none; }",
            ),
        ],
    );
    let root = scratch_directory.path();
    let package_directory = root.join("pkg");
    let unbound_directory = root.join("unbound_lib");
    let output_directory = root.join("host_out");
    fs::create_dir_all(&package_directory).unwrap();
    fs::create_dir_all(&output_directory).unwrap();
    let libraries = [
        system_library_request,
        BuildLibraryRequest {
            alias: ProjectName::parse("unbound").unwrap(),
            source: BuildDependencySource::Path(unbound_directory.to_str().unwrap().into()),
            max_reach: Default::default(),
        },
    ];
    let probe_path = output_directory.join("probe.txt");

    let probe_build = |extra_use: &str, blocked_statement: &str| {
        format!(
            r#"use {{system}}/filesystem/filesystem.omg as files;
use {{system}}/filesystem/filesystem_host.omg as paths;
{extra_use}
machine build(plan: @mutable BuildPlan) blocks? terminates? {{
    _ = blocks? |files|::Filesystem::write_all("/out/probe.txt" as + |paths|::Path, "W");
    {blocked_statement}
    plan.product = BuildProduct::Package {{ name: "probe" }};
}}"#
        )
    };
    let run_probe = |source: &str, diagnostic_sink: DiagnosticSinkGrant, session_name: &str| {
        project::write(&package_directory, &[("build.omg", source)]);
        let mut mappings = DirectoryMappings::default();
        mappings
            .grant(&output_directory, "/out", DirectoryAccess::ReadWrite)
            .unwrap();
        open_products(
            ProjectInput::WithBuildLibraries {
                file: &package_directory.join("build.omg"),
                libraries: &libraries,
            },
            &[host_profile],
            true,
            false,
            &root.join(session_name),
            RootBuildInputs {
                snapshot: Some(
                    BuildSnapshotRequest::for_activation(true).with_directories(mappings),
                ),
                diagnostic_sink,
                ..Default::default()
            },
        )
    };

    let sandbox_source = probe_build(
        "use {omega}/language/core/sandbox/streams.omg as sandbox;",
        "|sandbox|::SandboxOutput::write(\"hello\");",
    );
    let unbound_source = probe_build("use {unbound}/api.omg as api;", "|api|::Unbound::ping();");
    let program_source = probe_build(
        "use {omega}/build/program.omg as program;",
        "let args: [@[u8]; 0] = [];\n    _ = blocks? |program|::launch_program(\"/bin/tool\", @args[..]);",
    );

    // Negative cases: missing SandboxOutput sink, unmapped trait, and missing ProgramLaunch grant
    // must all reject before executing the observable write to `/out/probe.txt`.
    for (session_name, source, diagnostic_sink, expected_fragments) in [
        (
            "out-withheld",
            sandbox_source.as_str(),
            DiagnosticSinkGrant::Withheld,
            &["before entry", "StandardOutput diagnostic sink"][..],
        ),
        (
            "out-unbound",
            unbound_source.as_str(),
            DiagnosticSinkGrant::Default,
            &["before entry; no interpreter provider or host binding was supplied"][..],
        ),
        (
            "out-program",
            program_source.as_str(),
            DiagnosticSinkGrant::Default,
            &["uses `ProgramLaunch` without permission"][..],
        ),
    ] {
        let diagnostics = run_probe(source, diagnostic_sink, session_name)
            .err()
            .unwrap_or_else(|| panic!("{session_name} must reject before entry"));
        let report = format_diagnostics(&diagnostics);
        for expected_fragment in expected_fragments {
            assert!(
                report.contains(expected_fragment),
                "{session_name}: missing `{expected_fragment}`:\n{report}"
            );
        }
        assert!(
            !probe_path.exists(),
            "{session_name} performed an observable write before entry rejection"
        );
    }

    // Positive twin: supplying the diagnostic sink enters and performs the write.
    run_probe(&sandbox_source, DiagnosticSinkGrant::Bounded(64), "out-ok")
        .expect("installed SandboxOutput host binding must succeed");
    assert_eq!(fs::read(&probe_path).unwrap(), b"W");
    fs::remove_file(&probe_path).unwrap();
}
