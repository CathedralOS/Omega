// End-to-end checks that a preparing Build's interpreter providers, private staging, and directory grants govern only its immediate successor before entry.

#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::fs;
use std::process::{Command, Output, Stdio};

const SERVICE: &str = r#"public boundary trait Meter {
    machine read() -> u32 reaches none;
}"#;

const BACKINGS: &str = r#"use main.omg as api;
public Seventeen satisfies |api|::Meter {
    machine read() -> u32 reaches none { 17u32 }
}
public TwentyThree satisfies |api|::Meter {
    machine read() -> u32 reaches none { 23u32 }
}"#;

const PRODUCT_ENTRIES: &str = r#"public machine return_normally() {}
public machine trap() crashes? Trap { crash Trap; }"#;

#[derive(Clone, Copy)]
enum ProviderSource {
    Dependency, // Provider lives in a sibling `meter` package registered by stage 1.
    Local,      // Provider lives in the same `app` package as the staged Build.
}

enum ProductEntries {
    Separate, // Final product entry lives in `product.omg`, isolated from stage-1 Build imports.
    SharedWithBuild, // Final product entry is defined inside `configure.omg` to test Build-scope leakage refusal.
}

fn project(
    target: &str,
    provider: Option<&str>,
    source: ProviderSource,
    before_read: &str,
    entries: ProductEntries,
) -> TemporaryDirectory {
    let sandbox = TemporaryDirectory::create("staged-build-providers", false).unwrap();
    let application_directory = sandbox.path().join("app");
    fs::create_dir(&application_directory).unwrap();
    let (meter, import_root, dependency_import, registration) = match source {
        ProviderSource::Local => (application_directory.clone(), "", "", ""),
        ProviderSource::Dependency => {
            let meter = sandbox.path().join("meter");
            fs::create_dir(&meter).unwrap();
            fs::write(
                meter.join("build.omg"),
                r#"machine build(builder: @mutable BuildPlan) { builder.product = BuildProduct::Package { name: "meter" }; }"#,
            )
            .unwrap();
            (
                meter,
                "{meter}/",
                "use {omega}/build/dependency.omg;\n",
                r#"let source: DependencyDescription = |dependency|::from_source(Source::Path { location: "../meter" });
    _ = Build::dependency(builder, source);"#,
            )
        }
    };
    fs::write(meter.join("main.omg"), SERVICE).unwrap();
    fs::write(meter.join("backings.omg"), BACKINGS).unwrap();

    let (provider_files, selection) = match provider {
        Some(name) => (
            format!("use {import_root}main.omg as api; use {import_root}backings.omg;"),
            format!(
                "Build::select_provider::<|api|::Meter, |backings|::{name}>(builder, interpreter);"
            ),
        ),
        None => (String::new(), String::new()),
    };
    fs::write(
        application_directory.join("build.omg"),
        format!(
            r#"{dependency_import}{provider_files}
machine build(builder: @mutable BuildPlan) {{
    {registration}
    builder.product = BuildProduct::InterpretedBuild {{ entry: "configure.omg" }};
    {selection}
}}"#
        ),
    )
    .unwrap();
    let (product_import, qualifier, shared_entries) = match entries {
        ProductEntries::Separate => {
            fs::write(application_directory.join("product.omg"), PRODUCT_ENTRIES).unwrap();
            ("use product.omg as entries;", "|entries|::", "")
        }
        ProductEntries::SharedWithBuild => ("", "", PRODUCT_ENTRIES),
    };
    fs::write(
        application_directory.join("configure.omg"),
        format!(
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
    machine select_return(builder: @mutable BuildPlan) {{ Build::bind(builder, {target}::ProgramEntry, {qualifier}return_normally); }}
    machine select_trap(builder: @mutable BuildPlan) {{ Build::bind(builder, {target}::ProgramEntry, {qualifier}trap); }}
    machine reject(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Unselected; }}
}}
{shared_entries}"#
        ),
    )
    .unwrap();
    sandbox
}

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

fn run(project: &TemporaryDirectory) -> (Output, String) {
    let arguments = [&["run"][..], BUILD_INPUTS].concat();
    let output = project::omega(&project.path().join("app"), &arguments);
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output, report)
}

#[test]
fn changing_only_the_interpreter_selection_changes_the_final_product() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    for source in [ProviderSource::Dependency, ProviderSource::Local] {
        for (provider, native_trap) in [("Seventeen", false), ("TwentyThree", true)] {
            let fixture = project(
                host.target_name(),
                Some(provider),
                source,
                "",
                ProductEntries::Separate,
            );
            let (output, report) = run(&fixture);
            if native_trap {
                assert_eq!(output.status.code(), Some(203), "{provider}: {report}");
                assert!(
                    String::from_utf8_lossy(&output.stderr).contains("Psi crash: Trap"),
                    "{provider}: {report}"
                );
            } else {
                assert!(output.status.success(), "{provider}: {report}");
                assert!(
                    output.stdout.is_empty() && output.stderr.is_empty(),
                    "{provider}: {report}"
                );
            }

            let compiled = project::build_and_run(&fixture.path().join("app"), BUILD_INPUTS);
            if native_trap {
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
    let fixture = project(
        "linux_x86_64",
        None,
        ProviderSource::Dependency,
        poison,
        ProductEntries::Separate,
    );
    let (output, report) = run(&fixture);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("before entry; no interpreter provider or host binding was supplied"),
        "{report}"
    );
    assert!(
        !report.contains("requires a PackageBinding this activation issued"),
        "{report}"
    );

    let admitted = project(
        "linux_x86_64",
        Some("Seventeen"),
        ProviderSource::Dependency,
        poison,
        ProductEntries::Separate,
    );
    let (output, report) = run(&admitted);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("requires a PackageBinding this activation issued"),
        "{report}"
    );
}

#[test]
fn the_selected_build_provider_must_have_its_imports_before_entry() {
    let backings = format!(
        "use future.omg;\n{}",
        BACKINGS.replace("17u32", "|future|::read()")
    );
    for (provider, refusal) in [
        ("Seventeen", "no admitted logical file `future.omg`"),
        (
            "TwentyThree",
            "Build path must be a normalized relative path",
        ),
    ] {
        let fixture = project(
            "linux_x86_64",
            Some(provider),
            ProviderSource::Local,
            r#"_ = Build::source_path(builder, "../entered");"#,
            ProductEntries::Separate,
        );
        fs::write(fixture.path().join("app/backings.omg"), &backings).unwrap();
        let (output, report) = run(&fixture);
        assert!(!output.status.success(), "{provider}: {report}");
        assert!(report.contains(refusal), "{provider}: {report}");
    }
}

#[test]
fn a_shared_product_entry_cannot_use_the_builds_meter_dependency() {
    let fixture = project(
        "linux_x86_64",
        Some("Seventeen"),
        ProviderSource::Dependency,
        "",
        ProductEntries::SharedWithBuild,
    );
    let (output, report) = run(&fixture);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("dependency `meter` is unavailable in the product scope"),
        "{report}"
    );
    assert!(report.contains("configure.omg:1:5"), "{report}");
}

#[test]
fn sandbox_standard_output_and_system_editor_guide() {
    use package_manager::project::{
        DiagnosticSinkGrant, ProjectInput, RootBuildInputs, open_products,
    };
    use target::TargetProfile;

    let Some(target) = TargetProfile::host_if_supported() else {
        return;
    };
    let root = support::repository_root();
    package_compilation::toolchain_library::configure(&root.join("source/library")).unwrap();
    let work = TemporaryDirectory::create("stock-successor-console", false).unwrap();
    let project = work.path().join("editor");
    fs::create_dir_all(&project).unwrap();
    let guide = fs::read_to_string(root.join("wiki/language_guide/packages.md")).unwrap();
    let (_, guide) = guide
        .split_once("## Using the same console in a Build and an application")
        .expect("the packages guide contains the staged editor");
    for filename in ["build.omg", "build_0.omg", "generated.omg", "main.omg"] {
        let opening = format!("```omega\n// {filename}");
        let (_, example) = guide
            .split_once(&opening)
            .expect("the guide names its source file");
        let (_, source) = example.split_once('\n').unwrap();
        let (source, _) = source.split_once("\n```").unwrap();
        let source = if filename == "build_0.omg" {
            source.replace(
                "linux_x86_64::ProgramEntry",
                &format!("{}::ProgramEntry", target.target_name()),
            )
        } else {
            source.to_owned()
        };
        fs::write(project.join(filename), source).unwrap();
    }

    let outputs = work.path().join("outputs");
    fs::create_dir(&outputs).unwrap();
    let product = package_manager::project::open_product(
        &project.join("build.omg"),
        target,
        true,
        &outputs,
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

    let plan = product.product_stage(&[target]).unwrap();
    let program = plan.program(target, Vec::new()).unwrap();
    let compiler::Artifact::Native(output) = compiler::compile(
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
    let file = work.path().join(if cfg!(windows) {
        "editor.exe"
    } else {
        "editor-bin"
    });
    let artifact = output.retained_native_artifact().unwrap();
    fs::write(&file, &artifact.image().output().bytes).unwrap();
    platform_custody::file_publication::make_executable(&file).unwrap();
    let execution = Command::new(file).output().unwrap();
    assert!(execution.status.success(), "{execution:?}");
    assert_eq!(execution.stdout, b"editor started\n");

    // Pre-entry negative cases: poison build_0.omg before its announce call so
    // any entry into build_0.omg would report the fabricated PackageBinding.
    let original_build = fs::read_to_string(project.join("build.omg")).unwrap();
    let original_stage = fs::read_to_string(project.join("build_0.omg")).unwrap();
    let poisoned_stage = original_stage.replace(
        "|generated|::announce(\"configuring editor\");",
        "let fabricated: PackageBinding = PackageBinding {};\n    Build::validate(build, @fabricated);\n    |generated|::announce(\"configuring editor\");",
    );
    assert_ne!(poisoned_stage, original_stage);
    fs::write(project.join("build_0.omg"), &poisoned_stage).unwrap();

    // Negative 1: retain InterpreterConsole, withhold the diagnostic sink.
    let withheld_directory = work.path().join("withheld");
    fs::create_dir(&withheld_directory).unwrap();
    let withheld = open_products(
        ProjectInput::Staged(&project.join("build.omg")),
        &[target],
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
    let withheld_report = withheld
        .iter()
        .map(|diagnostic| diagnostic.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        withheld_report.contains("before entry")
            && withheld_report.contains("StandardOutput diagnostic sink"),
        "{withheld_report}"
    );
    assert!(
        !withheld_report.contains("requires a PackageBinding this activation issued"),
        "{withheld_report}"
    );

    // Negative 2: remove interpreter provider supply for Console altogether.
    let without_provider = original_build.replace(
        "Build::select_provider::<|console|::Console, |console|::InterpreterConsole>(\n        build, interpreter\n    );",
        "",
    );
    assert_ne!(without_provider, original_build);
    fs::write(project.join("build.omg"), &without_provider).unwrap();
    let missing_directory = work.path().join("missing-provider");
    fs::create_dir(&missing_directory).unwrap();
    let missing = package_manager::project::open_product(
        &project.join("build.omg"),
        target,
        true,
        &missing_directory,
        None,
    )
    .err()
    .expect("omitting the interpreter provider must fail before build_0.omg enters");
    let missing_report = missing
        .iter()
        .map(|diagnostic| diagnostic.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        missing_report
            .contains("before entry; no interpreter provider or host binding was supplied"),
        "{missing_report}"
    );
    assert!(
        !missing_report.contains("requires a PackageBinding this activation issued"),
        "{missing_report}"
    );
}

#[test]
fn a_returned_dependency_reads_only_its_own_captured_package() {
    let sandbox = TemporaryDirectory::create("board-filesystem", false).unwrap();
    let application_directory = sandbox.path().join("app");
    let board = sandbox.path().join("board");
    fs::create_dir(&application_directory).unwrap();
    fs::create_dir(&board).unwrap();
    fs::write(application_directory.join("build.omg"), r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    let board: DependencyDescription = |dependency|::from_source(Source::Path { location: "../board" });
    _ = |dependency|::add(plan, board);
    plan.product = BuildProduct::Package { name: "firmware" };
}"#).unwrap();
    fs::write(board.join("configure.omg"), r#"use {system}/filesystem/filesystem.omg as files;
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
}"#).unwrap();
    let library = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| support::repository_root().join("source/library"));
    let system = library.join("system");
    let check = || {
        let output = Command::new(env!("CARGO_BIN_EXE_omega"))
            .env("OMEGA_LIBRARY_ROOT", &library)
            .args([
                "--check",
                "--build-input",
                "build.omg",
                "--build-input",
                "board.cfg",
                "build.omg",
            ])
            .current_dir(&application_directory)
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        (output.status, report)
    };
    fs::write(application_directory.join("board.cfg"), b"P").unwrap();
    fs::write(board.join("board.cfg"), b"R").unwrap();
    prepare_stock_filesystem(&board, &system);
    let (status, report) = check();
    assert!(status.success(), "{report}");

    fs::remove_file(board.join("board.cfg")).unwrap();
    let (status, report) = check();
    assert!(!status.success(), "{report}");
    assert!(report.contains("board-input-was-absent.omg"), "{report}");

    let copy = sandbox.path().join("another-system");
    fs::create_dir_all(copy.join("filesystem")).unwrap();
    for name in [
        "filesystem/filesystem.omg",
        "filesystem/filesystem_host.omg",
    ] {
        fs::copy(system.join(name), copy.join(name)).unwrap();
    }
    fs::write(
        copy.join("build.omg"),
        r#"machine build(plan: @mutable BuildPlan) {
        plan.product = BuildProduct::Package { name: "system" };
    }"#,
    )
    .unwrap();
    prepare_stock_filesystem(&board, &copy);
    let (status, report) = check();
    assert!(!status.success(), "{report}");
    assert!(
        report.contains("no interpreter provider or host binding was supplied"),
        "{report}"
    );
}

fn prepare_stock_filesystem(board: &std::path::Path, library: &std::path::Path) {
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
}"#.replace("SYSTEM_PATH", &library.to_string_lossy().replace('\\', "/"));
    fs::write(board.join("build.omg"), source).unwrap();
}

#[test]
fn a_generator_writes_an_ordinary_file_in_its_own_private_staging() {
    let sandbox = TemporaryDirectory::create("generator-filesystem", false).unwrap();
    let root = sandbox.path();
    let library = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| support::repository_root().join("source/library"));
    prepare_stock_filesystem(root, &library.join("system"));
    fs::write(root.join("configure.omg"), r#"use {system}/filesystem/filesystem.omg as files;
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
}"#).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .env("OMEGA_LIBRARY_ROOT", library)
        .current_dir(root)
        .args(["build", "build.omg"])
        .output()
        .unwrap();
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.success(), "{report}");
    let published = report
        .lines()
        .find_map(|line| line.strip_prefix("published completed build outputs to "))
        .unwrap_or_else(|| panic!("missing generator output: {report}"));
    assert_eq!(
        fs::read(std::path::Path::new(published).join("files/generated.omg")).unwrap(),
        b"public machine answer() -> u32 { 17u32 }"
    );
    assert!(!root.join("generated.omg").exists());
}

#[test]
fn a_returned_directory_supplies_the_successor_entry_import_and_runtime_file() {
    let sandbox = TemporaryDirectory::create("generated-successor-package", false).unwrap();
    let root = sandbox.path();
    let library = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| support::repository_root().join("source/library"));
    prepare_stock_filesystem(root, &library.join("system"));

    let entry = r#"use {omega}/build/filesystem.omg as fs;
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
    let generator = r#"use {system}/filesystem/filesystem.omg as files;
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
    .replace("ENTRY", &entry.escape_default().to_string());
    fs::write(
        root.join("parent_only.omg"),
        "public machine valid(value: u8) -> bool8 { false }",
    )
    .unwrap();
    let run = |generator: &str, select: &str| {
        fs::write(
            root.join("configure.omg"),
            generator.replace("SELECT", select),
        )
        .unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_omega"))
            .env("OMEGA_LIBRARY_ROOT", &library)
            .current_dir(root)
            .args(["build", "build.omg"])
            .output()
            .unwrap();
        (
            result.status.success(),
            format!(
                "{}{}",
                String::from_utf8_lossy(&result.stdout),
                String::from_utf8_lossy(&result.stderr)
            ),
        )
    };
    let select = r#"let generated: BuildPath = Build::output_path(plan, "generated");
    plan.package_root = BuildPackageRoot::Directory { path: generated };"#;
    let (command_succeeded, report) = run(&generator, select);
    assert!(command_succeeded, "{report}");
    for name in ["generated", "sibling.omg"] {
        assert!(!root.join(name).exists(), "{name} escaped private staging");
    }

    let (command_succeeded, report) = run(&generator, "");
    assert!(
        !command_succeeded && report.contains("next.omg"),
        "{report}"
    );
    let (command_succeeded, report) = run(
        &generator.replace("use policy.omg;", "use parent_only.omg as policy;"),
        select,
    );
    assert!(
        !command_succeeded && report.contains("parent_only.omg"),
        "{report}"
    );
    let (command_succeeded, report) = run(
        &generator.replace("use policy.omg;", "use sibling.omg as policy;"),
        select,
    );
    assert!(
        !command_succeeded && report.contains("sibling.omg"),
        "{report}"
    );
    let (command_succeeded, report) = run(
        &generator,
        "plan.package_root = BuildPackageRoot::Directory { path: BuildPath {} };",
    );
    assert!(!command_succeeded && report.contains("issued"), "{report}");
}

#[test]
fn successor_runtime_directories_are_narrowed_and_end_at_the_next_build() {
    let sandbox = TemporaryDirectory::create("successor-runtime-directories", false).unwrap();
    let root = sandbox.path();
    let sdk = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| support::repository_root().join("source/library"));
    let package = root.join("package");
    fs::create_dir_all(package.join("sdk/headers")).unwrap();
    fs::write(package.join("sdk/headers/input"), b"R").unwrap();
    fs::write(package.join("sdk/secret"), b"S").unwrap();
    prepare_stock_filesystem(&package, &sdk.join("system"));
    let preparing = fs::read_to_string(package.join("build.omg")).unwrap();
    let choose = r#"let headers: BuildPath = Build::source_path(plan, "sdk/headers");
    let out: BuildPath = Build::output_path(plan, "");
    plan.directories = Build::map_readonly(plan.directories, headers, "/sdk");
    plan.directories = Build::map_readwrite(plan.directories, out, "/out");"#;
    fs::write(
        package.join("build.omg"),
        preparing.replace("    plan.product", &format!("{choose}\n    plan.product")),
    )
    .unwrap();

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
    let next_template = preparing
        .replace(
            "machine build(plan: @mutable BuildPlan) {",
            "machine build(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {",
        )
        .replace(
            "    plan.product",
            &format!("{checks}\n    DIRECTORIES\n    plan.product"),
        )
        .replace("configure.omg", "last.omg");
    fs::write(
        package.join("configure.omg"),
        format!(
            "{imports}{}{helper_definitions}",
            next_template.replace("DIRECTORIES", "")
        ),
    )
    .unwrap();
    fs::write(package.join("last.omg"), format!("{imports}{}", r#"machine build(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {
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
machine failed() crashes? Trap { crash Trap; }"#)).unwrap();
    let check = || {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args([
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
            ])
            .current_dir(&package)
            .output()
            .unwrap()
    };
    for directories in ["", "plan.directories = BuildDirectories {};"] {
        fs::write(
            package.join("configure.omg"),
            format!(
                "{imports}{}{helper_definitions}",
                next_template.replace("DIRECTORIES", directories)
            ),
        )
        .unwrap();
        let result = check();
        assert!(
            result.status.success(),
            "directories `{directories}` failed: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(fs::read(package.join("sdk/headers/input")).unwrap(), b"R");
        assert!(!package.join("test").exists());
        assert!(!package.join("stage2_scratch.txt").exists());
        assert!(!package.join("stage3_scratch.txt").exists());
    }

    for (selection, expected) in [
        (
            choose.replace("map_readonly", "map_readwrite"),
            "cannot be delegated read-write",
        ),
        (
            choose.replace("\"/out\"", "\"/sdk\""),
            "duplicate guest directory",
        ),
        (
            choose.replace("sdk/headers", "sdk/headers/input"),
            "directory",
        ),
    ] {
        fs::write(
            package.join("build.omg"),
            preparing.replace(
                "    plan.product",
                &format!("{selection}\n    plan.product"),
            ),
        )
        .unwrap();
        let result = check();
        assert!(!result.status.success());
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn explicitly_forwarding_a_runtime_subtree_keeps_its_shadowing_readonly_mount() {
    let sandbox = TemporaryDirectory::create("forward-runtime-directories", false).unwrap();
    let root = sandbox.path();
    let project = root.join("package");
    let parent = root.join("incoming");
    let private = root.join("private");
    fs::create_dir(&project).unwrap();
    fs::create_dir_all(parent.join("team/private")).unwrap();
    fs::create_dir(&private).unwrap();
    fs::write(parent.join("team/private/key"), b"H").unwrap();
    fs::write(private.join("key"), b"R").unwrap();

    let sdk = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| support::repository_root().join("source/library"));
    prepare_stock_filesystem(&project, &sdk.join("system"));
    let preparing = fs::read_to_string(project.join("build.omg")).unwrap();
    let select = |source: &str| {
        fs::write(
        project.join("build.omg"),
        preparing.replace("    plan.product", &format!(r#"    plan.directories = Build::forward_readwrite(plan.directories, "{source}", "/team");
    plan.product"#)),
    ).unwrap()
    };
    fs::write(project.join("configure.omg"), r#"use {system}/filesystem/filesystem.omg as files;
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
"#).unwrap();
    let check = || {
        Command::new(env!("CARGO_BIN_EXE_omega"))
            .args(["--check", "--build-directories-readwrite"])
            .arg(format!("{}::/incoming", parent.display()))
            .arg("--build-directories-readonly")
            .arg(format!("{}::/incoming/team/private", private.display()))
            .arg("build.omg")
            .current_dir(&project)
            .output()
            .unwrap()
    };
    select("/incoming/team");
    let result = check();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(fs::read(parent.join("team/result")).unwrap(), b"W");
    assert_eq!(fs::read(parent.join("team/private/key")).unwrap(), b"H");
    assert_eq!(fs::read(private.join("key")).unwrap(), b"R");
    assert!(!parent.join("result").exists());
    for path in ["/incoming/team/private", "/not-granted"] {
        select(path);
        let result = check();
        assert!(!result.status.success());
        assert!(
            String::from_utf8_lossy(&result.stderr).contains("cannot forward directory"),
            "{}",
            String::from_utf8_lossy(&result.stderr)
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

    let Some(host) = TargetProfile::host_if_supported() else {
        return;
    };
    let library = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| support::repository_root().join("source/library"));
    package_compilation::toolchain_library::configure(&library).unwrap();

    let sandbox = TemporaryDirectory::create("concurrent-child-views", false).unwrap();
    let root = sandbox.path();
    let directory_a = root.join("dir_a");
    let directory_b = root.join("dir_b");
    let child = root.join("child");
    let parent = root.join("parent");
    fs::create_dir_all(&directory_a).unwrap();
    fs::create_dir_all(&directory_b).unwrap();
    fs::create_dir_all(&child).unwrap();
    fs::create_dir_all(&parent).unwrap();
    fs::write(directory_a.join("tag.txt"), b"A").unwrap();
    fs::write(directory_b.join("tag.txt"), b"B").unwrap();

    prepare_stock_filesystem(&child, &library.join("system"));
    let child_stage1 = fs::read_to_string(child.join("build.omg")).unwrap();
    fs::write(
        child.join("build.omg"),
        child_stage1.replace(
            "    plan.product",
            "    plan.directories = Build::forward_readonly(plan.directories, \"/view\", \"/view\");\n    plan.product",
        ),
    )
    .unwrap();
    fs::write(
        child.join("configure.omg"),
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
    )
    .unwrap();
    fs::write(
        parent.join("build.omg"),
        r#"use {omega}/build/dependency.omg;
machine build(plan: @mutable BuildPlan) {
    let opts: DependencyOptions = |dependency|::remap_directory(plan, DependencyOptions {}, "/input", "/view");
    _ = Build::dependency(plan, Source::Path { location: "../child" }, opts);
    plan.product = BuildProduct::Package { name: "parent" };
}"#,
    )
    .unwrap();

    let run_parent =
        |grant_directory: &std::path::Path, output_directory: &std::path::Path| -> String {
            let mut directory_mappings = DirectoryMappings::default();
            directory_mappings
                .grant(grant_directory, "/input", DirectoryAccess::ReadOnly)
                .unwrap();
            let products = open_products(
                ProjectInput::Staged(&parent.join("build.omg")),
                &[host],
                true,
                false,
                output_directory,
                RootBuildInputs {
                    snapshot: Some(
                        BuildSnapshotRequest::for_activation(false)
                            .with_directories(directory_mappings),
                    ),
                    ..Default::default()
                },
            )
            .unwrap();
            let inputs = products.select(host).unwrap().package_inputs().unwrap();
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
                run_parent(&directory_a, &output_a)
            });
            let right = scope.spawn(|| {
                barrier.wait();
                run_parent(&directory_b, &output_b)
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
    let ungranted = open_products(
        ProjectInput::Staged(&child.join("build.omg")),
        &[host],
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
    let ungranted_report = ungranted
        .iter()
        .map(|diagnostic| diagnostic.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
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

    let Some(host) = TargetProfile::host_if_supported() else {
        return;
    };
    let library = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| support::repository_root().join("source/library"));
    package_compilation::toolchain_library::configure(&library).unwrap();

    let system = BuildLibraryRequest {
        alias: ProjectName::parse("system").unwrap(),
        source: BuildDependencySource::Path(library.join("system").to_str().unwrap().into()),
        max_reach: DependencyReach::from_checked_services(
            [
                "FilesystemContentRead",
                "FilesystemContentWrite",
                "FilesystemMetadataMutation",
                "FilesystemNamespaceMutation",
            ]
            .map(|name| {
                format!(
                    r"trait-application(declaration(nominal\(toolchain-owner\,path\({name}\)\)),arguments(),lifetimes())"
                )
            }),
        ),
    };

    let sandbox = TemporaryDirectory::create("missing-binding-before-write", false).unwrap();
    let root = sandbox.path();
    let package_directory = root.join("pkg");
    let unbound_library = root.join("unbound_lib");
    let output_directory = root.join("host_out");
    fs::create_dir_all(&package_directory).unwrap();
    fs::create_dir_all(&unbound_library).unwrap();
    fs::create_dir_all(&output_directory).unwrap();
    fs::write(
        unbound_library.join("build.omg"),
        r#"machine build(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "unbound_lib" }; }"#,
    )
    .unwrap();
    fs::write(
        unbound_library.join("api.omg"),
        r#"public boundary trait Unbound {
    machine ping() reaches none;
}"#,
    )
    .unwrap();
    let unbound_library_request = BuildLibraryRequest {
        alias: ProjectName::parse("unbound").unwrap(),
        source: BuildDependencySource::Path(unbound_library.to_str().unwrap().into()),
        max_reach: Default::default(),
    };
    let libraries = [system, unbound_library_request];
    let probe = output_directory.join("probe.txt");

    let run = |source: &str, diagnostic_sink: DiagnosticSinkGrant, session_name: &str| {
        fs::write(package_directory.join("build.omg"), source).unwrap();
        let mut directory_mappings = DirectoryMappings::default();
        directory_mappings
            .grant(&output_directory, "/out", DirectoryAccess::ReadWrite)
            .unwrap();
        open_products(
            ProjectInput::WithBuildLibraries {
                file: &package_directory.join("build.omg"),
                libraries: &libraries,
            },
            &[host],
            true,
            false,
            &root.join(session_name),
            RootBuildInputs {
                snapshot: Some(
                    BuildSnapshotRequest::for_activation(true).with_directories(directory_mappings),
                ),
                diagnostic_sink,
                ..Default::default()
            },
        )
    };

    // Case 1: SandboxOutput::write after an observable write.
    let sandbox_source = r#"use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;
use {omega}/language/core/sandbox/streams.omg as sandbox;
machine build(plan: @mutable BuildPlan) blocks? terminates? {
    _ = blocks? |files|::Filesystem::write_all("/out/probe.txt" as + |paths|::Path, "W");
    |sandbox|::SandboxOutput::write("hello");
    plan.product = BuildProduct::Package { name: "probe" };
}"#;
    let withheld = run(
        sandbox_source,
        DiagnosticSinkGrant::Withheld,
        "out-withheld",
    )
    .err()
    .expect("withheld diagnostic sink must reject before entry");
    let withheld_report = withheld
        .iter()
        .map(|diagnostic| diagnostic.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        withheld_report.contains("before entry")
            && withheld_report.contains("StandardOutput diagnostic sink"),
        "{withheld_report}"
    );
    assert!(
        !probe.exists(),
        "missing SandboxOutput host binding must reject before the first observable write"
    );

    // Positive twin: supplying the diagnostic sink enters and performs the write.
    run(sandbox_source, DiagnosticSinkGrant::Bounded(64), "out-ok")
        .expect("installed SandboxOutput host binding must succeed");
    assert_eq!(fs::read(&probe).unwrap(), b"W");
    fs::remove_file(&probe).unwrap();

    // Case 2: Unmapped boundary trait after an observable write.
    let unbound_source = r#"use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;
use {unbound}/api.omg as api;
machine build(plan: @mutable BuildPlan) blocks? terminates? {
    _ = blocks? |files|::Filesystem::write_all("/out/probe.txt" as + |paths|::Path, "W");
    |api|::Unbound::ping();
    plan.product = BuildProduct::Package { name: "probe" };
}"#;
    let unbound = run(unbound_source, DiagnosticSinkGrant::Default, "out-unbound")
        .err()
        .expect("unmapped boundary trait must reject before entry");
    let unbound_report = unbound
        .iter()
        .map(|diagnostic| diagnostic.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        unbound_report
            .contains("before entry; no interpreter provider or host binding was supplied"),
        "{unbound_report}"
    );
    assert!(
        !probe.exists(),
        "missing provider/host binding must reject before the first observable write"
    );

    // Case 3: omega::build ProgramLaunch binding without a ProgramLaunch grant.
    let program_source = r#"use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;
use {omega}/build/program.omg as program;
machine build(plan: @mutable BuildPlan) blocks? terminates? {
    _ = blocks? |files|::Filesystem::write_all("/out/probe.txt" as + |paths|::Path, "W");
    let args: [@[u8]; 0] = [];
    _ = blocks? |program|::launch_program("/bin/tool", @args[..]);
    plan.product = BuildProduct::Package { name: "probe" };
}"#;
    let program_diagnostics = run(program_source, DiagnosticSinkGrant::Default, "out-program")
        .err()
        .expect("missing ProgramLaunch ceiling must reject before entry");
    let program_report = program_diagnostics
        .iter()
        .map(|diagnostic| diagnostic.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        program_report.contains("uses `ProgramLaunch` without permission"),
        "{program_report}"
    );
    assert!(
        !probe.exists(),
        "missing ProgramLaunch host binding must reject before the first observable write"
    );
}
