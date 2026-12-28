// End-to-end checks that invoker-supplied Build directory grants enforce read-only/read-write
// isolation without affecting Product publication or `--run-directories-*`.

use super::project;
use package_compilation::BuildSnapshotRequest;
use package_compilation::build_declarations::{
    BuildDeclaration, BuildDependencySource, ProjectName,
};
use package_manager::project::{BuildLibraryRequest, ProjectInput, RootBuildInputs, open_products};
use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMappings};
use semantic_vocabulary::dependency_reach::DependencyReach;
use std::fs;
use target::TargetProfile;

fn resolved_library_root() -> std::path::PathBuf {
    std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(project::library_root_directory)
}

#[test]
fn the_initial_build_reads_and_creates_only_with_the_appropriate_directory_grant() {
    let scratch_directory = project::stage(
        "initial-build-directories",
        &[
            (
                "package/grammar.omg",
                "public machine expected() -> u8 { 82u8 }",
            ),
            ("host/grammar.omg", "this host file is data"),
        ],
    );
    let package_directory = scratch_directory.path().join("package");
    let host_directory = scratch_directory.path().join("host");
    let entry_path = package_directory.join("build.omg");
    project::write(
        &package_directory,
        &[(
            "build.omg",
            "use grammar.omg;\n\
use {system}/filesystem/filesystem.omg as files;\n\
use {system}/filesystem/filesystem_host.omg as paths;\n\
machine build(plan: @mutable BuildPlan) blocks? {\n\
    mutable data: [u8; 1] = [0u8];\n\
    let read: |files|::IoResult = blocks? |files|::Filesystem::read_all(\n\
        \"/grammar/sql.txt\" as + |paths|::Path, @mutable data[..], 1u64);\n\
    transition read {\n\
        |files|::IoResult::Ok { count } -> matched(plan, count, data[0]),\n\
        |files|::IoResult::Error { kind } -> refused(plan, kind)\n\
    }\n\
    machine matched(plan: @mutable BuildPlan, count: u64, value: u8) {\n\
        match count == 1u64 && value == |grammar|::expected() { true -> selected(plan), false -> wrong(plan) };\n\
    }\n\
    machine selected(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: \"read_grammar\" }; }\n\
    machine refused(plan: @mutable BuildPlan, kind: |files|::ErrorKind) {\n\
        transition kind { |files|::ErrorKind::PermissionDenied -> denied(plan), _ -> wrong(plan) }\n\
    }\n\
    machine denied(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: \"ungranted\" }; }\n\
    machine wrong(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: \"wrong\" }; }\n\
}",
        )],
    );

    let library_root = resolved_library_root();
    package_compilation::toolchain_library::configure(&library_root).unwrap();
    let system_library = BuildLibraryRequest {
        alias: ProjectName::parse("system").unwrap(),
        source: BuildDependencySource::Path(library_root.join("system").to_str().unwrap().into()),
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
    let host_target = TargetProfile::host_if_supported().unwrap();
    let assert_evaluated_package = |directories: DirectoryMappings, expected_name: &str| {
        let products = open_products(
            ProjectInput::WithBuildLibraries {
                file: &entry_path,
                libraries: std::slice::from_ref(&system_library),
            },
            &[host_target],
            true,
            false,
            &scratch_directory.path().join(expected_name),
            RootBuildInputs {
                snapshot: Some(
                    BuildSnapshotRequest::for_activation(false).with_directories(directories),
                ),
                ..Default::default()
            },
        )
        .unwrap();
        let configuration = &products
            .select(host_target)
            .unwrap()
            .evaluated()
            .configuration;
        let Some(BuildDeclaration::Package(package)) = &configuration.project_declaration else {
            panic!("expected a package");
        };
        assert_eq!(package.name.as_str(), expected_name);
    };

    let mut readonly_mappings = DirectoryMappings::default();
    readonly_mappings
        .grant(&host_directory, "/grammar", DirectoryAccess::ReadOnly)
        .unwrap();
    fs::write(host_directory.join("sql.txt"), b"R").unwrap();
    assert_evaluated_package(readonly_mappings.clone(), "read_grammar");
    assert_evaluated_package(DirectoryMappings::default(), "ungranted");

    fs::write(host_directory.join("sql.txt"), b"AB").unwrap();
    project::write(
        &package_directory,
        &[(
            "build.omg",
            "use {system}/filesystem/filesystem.omg as files;\n\
use {system}/filesystem/filesystem_host.omg as paths;\n\
machine build(plan: @mutable BuildPlan) blocks? crashes? Trap {\n\
    let opened: |files|::OpenResult = blocks? |files|::Filesystem::open(\"/grammar/sql.txt\" as + |paths|::Path);\n\
    transition opened {\n\
        |files|::OpenResult::Ok { file } -> blocks? consume(plan, file),\n\
        _ -> failed()\n\
    }\n\
    machine consume(plan: @mutable BuildPlan, file: |files|::File) blocks? crashes? Trap {\n\
        mutable first: [u8; 1];\n\
        mutable second: [u8; 1];\n\
        let a: |files|::IoResult = blocks? |files|::Filesystem::read(file, @mutable first[..], 1u64);\n\
        let b: |files|::IoResult = blocks? |files|::Filesystem::read(file, @mutable second[..], 1u64);\n\
        let end: |files|::IoResult = blocks? |files|::Filesystem::read(file, @mutable second[..], 1u64);\n\
        let closed: |files|::UnitResult = blocks? |files|::Filesystem::close(file);\n\
        let duplicate: |files|::UnitResult = blocks? |files|::Filesystem::close(file);\n\
        match closed_again(duplicate) && read_count(a, 1u64) && read_count(b, 1u64) && read_count(end, 0u64) && first[0] == 65u8 && second[0] == 66u8 {\n\
            true -> finish(plan, closed),\n\
            _ -> failed()\n\
        };\n\
    }\n\
    machine closed_again(value: |files|::UnitResult) -> bool8 {\n\
        transition value { |files|::UnitResult::Error { kind } -> invalid_file(kind), _ -> false }\n\
        machine invalid_file(kind: |files|::ErrorKind) -> bool8 {\n\
            transition kind { |files|::ErrorKind::BadDescriptor -> true, _ -> false }\n\
        }\n\
    }\n\
    machine read_count(value: |files|::IoResult, expected: u64) -> bool8 {\n\
        let outcome: bool8 = match value { |files|::IoResult::Ok { count } -> { count == expected }, _ -> false }; outcome\n\
    }\n\
    machine finish(plan: @mutable BuildPlan, closed: |files|::UnitResult) crashes? Trap {\n\
        match closed { |files|::UnitResult::Ok -> { plan.product = BuildProduct::Package { name: \"stream_reader\" }; }, _ -> failed() };\n\
    }\n\
    machine failed() crashes Trap { crash Trap; }\n\
}\n",
        )],
    );
    assert_evaluated_package(readonly_mappings.clone(), "stream_reader");

    project::write(
        &package_directory,
        &[(
            "build.omg",
            "use {system}/filesystem/filesystem.omg as files;\n\
use {system}/filesystem/filesystem_host.omg as paths;\n\
machine build(plan: @mutable BuildPlan) blocks? {\n\
    let made: |files|::UnitResult = blocks? |files|::Filesystem::create_dir(\"/grammar/generated\" as + |paths|::Path);\n\
    match made {\n\
        |files|::UnitResult::Ok -> { plan.product = BuildProduct::Package { name: \"created\" }; },\n\
        |files|::UnitResult::Error { kind } -> refused(plan, kind)\n\
    };\n\
    machine refused(plan: @mutable BuildPlan, kind: |files|::ErrorKind) {\n\
        match kind {\n\
            |files|::ErrorKind::PermissionDenied -> { plan.product = BuildProduct::Package { name: \"denied\" }; },\n\
            _ -> { plan.product = BuildProduct::Package { name: \"unexpected_error\" }; }\n\
        };\n\
    }\n\
}",
        )],
    );
    assert_evaluated_package(readonly_mappings, "denied");
    assert!(!host_directory.join("generated").exists());

    let mut writable_mappings = DirectoryMappings::default();
    writable_mappings
        .grant(&host_directory, "/grammar", DirectoryAccess::ReadWrite)
        .unwrap();
    assert_evaluated_package(writable_mappings, "created");
    assert!(host_directory.join("generated").is_dir());
}

#[test]
fn directory_grants_leave_the_drivers_product_publication_and_root_imports_alone() {
    let target_name = TargetProfile::host_if_supported().unwrap().target_name();
    let build_source = format!(
        "use main.omg as app;\nuse helper.omg;\n\
machine build(plan: @mutable BuildPlan) {{\n\
    |helper|::select(plan);\n\
    Build::bind(plan, {target_name}::ProgramEntry, |app|::main);\n\
}}"
    );
    let scratch_directory = project::stage(
        "build-mapping-publication",
        &[
            ("app/build.omg", &build_source),
            (
                "app/helper.omg",
                "public machine select(plan: @mutable BuildPlan) { plan.product = BuildProduct::Application { name: \"mapped\" }; }",
            ),
            ("app/main.omg", "machine main() {}"),
            ("host/helper.omg", "not source"),
        ],
    );
    let app_directory = scratch_directory.path().join("app");
    let host_directory = scratch_directory.path().join("host");
    let mapping_argument = format!("{}::/out", host_directory.display());
    let build_report = project::assert_omega_succeeds(
        &app_directory,
        &[
            "build",
            "--build-directories-readonly",
            &mapping_argument,
            "build.omg",
        ],
    );
    let published_path = build_report
        .lines()
        .find_map(|line| line.strip_prefix("published native output to "))
        .map(std::path::Path::new)
        .unwrap_or_else(|| panic!("{build_report}"))
        .canonicalize()
        .unwrap();
    let expected_build_directory = app_directory.join("build").canonicalize().unwrap();
    assert!(
        published_path.starts_with(&expected_build_directory) && published_path.is_file(),
        "{build_report}"
    );

    project::assert_omega_succeeds(
        &app_directory,
        &[
            "run",
            "--build-directories-readwrite",
            &mapping_argument,
            "build.omg",
        ],
    );
    assert_eq!(fs::read_dir(&host_directory).unwrap().count(), 1);
}

#[test]
fn initial_build_directory_mappings_isolate_mixed_grants_across_build_and_run() {
    let Some(host_target) = TargetProfile::host_if_supported() else {
        return;
    };
    let system_path = project::omega_path_literal(&resolved_library_root().join("system"));
    let forwarding_build = format!(
        "use {{omega}}/build/dependency.omg;\n\
use {{omega}}/language/core/authority/filesystem_authority.omg as authority;\n\
use helper.omg;\n\
machine build(plan: @mutable BuildPlan) {{\n\
    let allowed: [BoundaryServiceReference; 4] = [\n\
        Build::service::<|authority|::FilesystemContentRead>(plan),\n\
        Build::service::<|authority|::FilesystemContentWrite>(plan),\n\
        Build::service::<|authority|::FilesystemMetadataMutation>(plan),\n\
        Build::service::<|authority|::FilesystemNamespaceMutation>(plan)\n\
    ];\n\
    let system: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"{system_path}\" }});\n\
    _ = |dependency|::add(plan, system, @allowed[..]);\n\
    |helper|::configure_directories(plan);\n\
    plan.product = BuildProduct::InterpretedBuild {{ entry: \"configure.omg\" }};\n\
}}"
    );
    let isolation_check = format!(
        "use main.omg as app;\n\
use {{system}}/filesystem/filesystem.omg as files;\n\
use {{system}}/filesystem/filesystem_host.omg as paths;\n\
machine build(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {{\n\
    mutable byte: [u8; 1] = [0u8];\n\
    let ro_read: |files|::IoResult = blocks? |files|::Filesystem::read_all(\"/ro/input\" as + |paths|::Path, @mutable byte[..], 1u64);\n\
    transition ro_read {{ |files|::IoResult::Ok {{ count }} -> blocks? check_ro(plan, count, byte[0]), _ -> failed() }}\n\
    machine check_ro(plan: @mutable BuildPlan, count: u64, value: u8) blocks? crashes? Trap terminates? {{\n\
        transition count == 1u64 && value == 82u8 {{ true -> blocks? check_ro_write_denied(plan), false -> failed() }}\n\
    }}\n\
    machine check_ro_write_denied(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {{\n\
        let denied: |files|::UnitResult = blocks? |files|::Filesystem::write_all(\"/ro/input\" as + |paths|::Path, \"X\");\n\
        transition denied {{ |files|::UnitResult::Error {{ kind }} -> blocks? check_denied_then_write(plan, kind), |files|::UnitResult::Ok -> failed() }}\n\
    }}\n\
    machine check_denied_then_write(plan: @mutable BuildPlan, kind: |files|::ErrorKind) blocks? crashes? Trap terminates? {{\n\
        transition kind {{ |files|::ErrorKind::PermissionDenied -> blocks? write_rw(plan), _ -> failed() }}\n\
    }}\n\
    machine write_rw(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {{\n\
        let written: |files|::UnitResult = blocks? |files|::Filesystem::write_all(\"/rw/from_build\" as + |paths|::Path, \"B\");\n\
        transition written {{ |files|::UnitResult::Ok -> blocks? check_product_hidden(plan), _ -> failed() }}\n\
    }}\n\
    machine check_product_hidden(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {{\n\
        mutable hidden: [u8; 1] = [0u8];\n\
        let prod: |files|::IoResult = blocks? |files|::Filesystem::read_all(\"/prod_ro/input\" as + |paths|::Path, @mutable hidden[..], 1u64);\n\
        transition prod {{ |files|::IoResult::Error {{ kind }} -> check_prod_denied(plan, kind), |files|::IoResult::Ok {{ count }} -> failed() }}\n\
    }}\n\
    machine check_prod_denied(plan: @mutable BuildPlan, kind: |files|::ErrorKind) crashes? Trap {{\n\
        transition kind {{ |files|::ErrorKind::PermissionDenied -> emit_product(plan), _ -> failed() }}\n\
    }}\n\
    machine emit_product(plan: @mutable BuildPlan) {{\n\
        plan.product = BuildProduct::Application {{ name: \"mixed_isolated\" }};\n\
        Build::bind(plan, {}::ProgramEntry, |app|::main);\n\
    }}\n\
    machine failed() crashes Trap {{ crash Trap; }}\n\
}}",
        host_target.target_name()
    );
    let scratch_directory = project::stage(
        "initial-build-mixed-isolation",
        &[
            ("build_ro/input", "R"),
            ("build_ro/helper.omg", "host decoy"),
            ("build_rw/existing", "E"),
            ("prod_ro/input", "P"),
            ("prod_rw/existing", "Q"),
            ("app/build.omg", &forwarding_build),
            (
                "app/helper.omg",
                "public machine configure_directories(plan: @mutable BuildPlan) {\n\
    plan.directories = Build::forward_readonly(plan.directories, \"/ro\", \"/ro\");\n\
    plan.directories = Build::forward_readwrite(plan.directories, \"/rw\", \"/rw\");\n\
}",
            ),
            ("app/configure.omg", &isolation_check),
            ("app/main.omg", "public machine main() {}"),
        ],
    );
    let root = scratch_directory.path();
    let app_directory = root.join("app");
    let readonly_arg = format!("{}::/ro", root.join("build_ro").display());
    let readwrite_arg = format!("{}::/rw", root.join("build_rw").display());
    let product_readonly_arg = format!("{}::/prod_ro", root.join("prod_ro").display());
    let product_readwrite_arg = format!("{}::/prod_rw", root.join("prod_rw").display());

    // 1. Mixed access modes on `omega build` (read-only + read-write).
    project::assert_omega_succeeds(
        &app_directory,
        &[
            "build",
            "--build-directories-readonly",
            &readonly_arg,
            "--build-directories-readwrite",
            &readwrite_arg,
            "build.omg",
        ],
    );
    assert_eq!(fs::read(root.join("build_ro/input")).unwrap(), b"R");
    assert_eq!(fs::read(root.join("build_rw/from_build")).unwrap(), b"B");

    // 2. Mixed access modes + Build isolation from Product `--run-directories-*` on `omega run`.
    fs::remove_file(root.join("build_rw/from_build")).unwrap();
    project::assert_omega_succeeds(
        &app_directory,
        &[
            "run",
            "--build-directories-readonly",
            &readonly_arg,
            "--build-directories-readwrite",
            &readwrite_arg,
            "--run-directories-readonly",
            &product_readonly_arg,
            "--run-directories-readwrite",
            &product_readwrite_arg,
            "build.omg",
        ],
    );
    assert_eq!(fs::read(root.join("build_ro/input")).unwrap(), b"R");
    assert_eq!(fs::read(root.join("build_rw/from_build")).unwrap(), b"B");
    assert_eq!(fs::read(root.join("prod_ro/input")).unwrap(), b"P");
    assert_eq!(fs::read(root.join("prod_rw/existing")).unwrap(), b"Q");

    // 3. Default view without `--build-directories-*` denies `/ro/input` on both `build` and `run`.
    project::write(
        &app_directory,
        &[(
            "helper.omg",
            "public machine configure_directories(plan: @mutable BuildPlan) {}",
        )],
    );
    for command in ["build", "run"] {
        assert!(
            !project::omega(&app_directory, &[command, "build.omg"])
                .status
                .success(),
            "default view unexpectedly allowed /ro/input on `{command}`"
        );
    }
}
