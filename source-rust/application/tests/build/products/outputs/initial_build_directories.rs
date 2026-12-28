// End-to-end checks that invoker-supplied Build directory grants enforce read-only/read-write isolation without affecting Product publication or `--run-directories-*`.

use super::{project, support};

use package_compilation::BuildSnapshotRequest;
use package_compilation::build_declarations::{
    BuildDeclaration, BuildDependencySource, ProjectName,
};
use package_manager::project::{BuildLibraryRequest, ProjectInput, RootBuildInputs, open_products};
use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMappings};
use semantic_vocabulary::dependency_reach::DependencyReach;
use std::fs;
use target::TargetProfile;

#[test]
fn the_initial_build_reads_and_creates_only_with_the_appropriate_directory_grant() {
    let temporary_directory = project::stage(
        "initial-build-directories",
        &[
            (
                "package/grammar.omg",
                "public machine expected() -> u8 { 82u8 }",
            ),
            ("host/grammar.omg", "this host file is data"),
        ],
    );
    let package = temporary_directory.path().join("package");
    let host = temporary_directory.path().join("host");
    let entry = package.join("build.omg");
    fs::write(&entry, r#"use grammar.omg;
use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;
machine build(plan: @mutable BuildPlan) blocks? {
    mutable data: [u8; 1] = [0u8];
    let read: |files|::IoResult = blocks? |files|::Filesystem::read_all(
        "/grammar/sql.txt" as + |paths|::Path, @mutable data[..], 1u64);
    transition read {
        |files|::IoResult::Ok { count } -> matched(plan, count, data[0]),
        |files|::IoResult::Error { kind } -> refused(plan, kind)
    }
    machine matched(plan: @mutable BuildPlan, count: u64, value: u8) {
        match count == 1u64 && value == |grammar|::expected() {
            true -> selected(plan),
            false -> wrong(plan)
        };
    }
    machine selected(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "read_grammar" }; }
    machine refused(plan: @mutable BuildPlan, kind: |files|::ErrorKind) {
        transition kind {
            |files|::ErrorKind::PermissionDenied -> denied(plan),
            _ -> wrong(plan)
        }
    }
    machine denied(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "ungranted" }; }
    machine wrong(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "wrong" }; }
}"#).unwrap();

    let sdk = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| support::repository_root().join("source/library"));
    package_compilation::toolchain_library::configure(&sdk).unwrap();
    let library = BuildLibraryRequest {
        alias: ProjectName::parse("system").unwrap(),
        source: BuildDependencySource::Path(sdk.join("system").to_str().unwrap().into()),
        max_reach: DependencyReach::from_checked_services(
            [
                "FilesystemContentRead",
                "FilesystemContentWrite",
                "FilesystemMetadataMutation",
                "FilesystemNamespaceMutation",
            ]
            .map(|name| format!(r"trait-application(declaration(nominal\(toolchain-owner\,path\({name}\)\)),arguments(),lifetimes())")),
        ),
    };
    let target = TargetProfile::host_if_supported().unwrap();
    let run = |directories, expected| {
        let products = open_products(
            ProjectInput::WithBuildLibraries {
                file: &entry,
                libraries: std::slice::from_ref(&library),
            },
            &[target],
            true,
            false,
            &temporary_directory.path().join(expected),
            RootBuildInputs {
                snapshot: Some(
                    BuildSnapshotRequest::for_activation(false).with_directories(directories),
                ),
                ..Default::default()
            },
        )
        .unwrap();
        let config = &products.select(target).unwrap().evaluated().configuration;
        let Some(BuildDeclaration::Package(package)) = &config.project_declaration else {
            panic!("expected a package");
        };
        assert_eq!(package.name.as_str(), expected);
    };
    let mut granted = DirectoryMappings::default();
    granted
        .grant(&host, "/grammar", DirectoryAccess::ReadOnly)
        .unwrap();
    fs::write(host.join("sql.txt"), b"R").unwrap();
    run(granted.clone(), "read_grammar");
    run(DirectoryMappings::default(), "ungranted");

    fs::write(host.join("sql.txt"), b"AB").unwrap();
    fs::write(&entry, r#"use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;

machine build(plan: @mutable BuildPlan) blocks? crashes? Trap {
    let opened: |files|::OpenResult = blocks? |files|::Filesystem::open("/grammar/sql.txt" as + |paths|::Path);
    transition opened {
        |files|::OpenResult::Ok { file } -> blocks? consume(plan, file),
        _ -> failed()
    }
    machine consume(plan: @mutable BuildPlan, file: |files|::File) blocks? crashes? Trap {
        mutable first: [u8; 1];
        mutable second: [u8; 1];
        let a: |files|::IoResult = blocks? |files|::Filesystem::read(file, @mutable first[..], 1u64);
        let b: |files|::IoResult = blocks? |files|::Filesystem::read(file, @mutable second[..], 1u64);
        let end: |files|::IoResult = blocks? |files|::Filesystem::read(file, @mutable second[..], 1u64);
        let closed: |files|::UnitResult = blocks? |files|::Filesystem::close(file);
        let duplicate: |files|::UnitResult = blocks? |files|::Filesystem::close(file);
        match closed_again(duplicate) && read_count(a, 1u64) && read_count(b, 1u64) && read_count(end, 0u64) && first[0] == 65u8 && second[0] == 66u8 {
            true -> finish(plan, closed),
            _ -> failed()
        };
    }
    machine closed_again(value: |files|::UnitResult) -> bool8 {
        transition value {
            |files|::UnitResult::Error { kind } -> invalid_file(kind),
            _ -> false
        }
        machine invalid_file(kind: |files|::ErrorKind) -> bool8 {
            transition kind { |files|::ErrorKind::BadDescriptor -> true, _ -> false }
        }
    }
    machine read_count(value: |files|::IoResult, expected: u64) -> bool8 {
        let outcome: bool8 = match value { |files|::IoResult::Ok { count } -> { count == expected }, _ -> false }; outcome
    }
    machine finish(plan: @mutable BuildPlan, closed: |files|::UnitResult) crashes? Trap {
        match closed {
            |files|::UnitResult::Ok -> { plan.product = BuildProduct::Package { name: "stream_reader" }; },
            _ -> failed()
        };
    }
    machine failed() crashes Trap { crash Trap; }
}
"#).unwrap();
    run(granted.clone(), "stream_reader");

    fs::write(&entry, r#"use {system}/filesystem/filesystem.omg as files;
use {system}/filesystem/filesystem_host.omg as paths;
machine build(plan: @mutable BuildPlan) blocks? {
    let made: |files|::UnitResult = blocks? |files|::Filesystem::create_dir(
        "/grammar/generated" as + |paths|::Path);
    match made {
        |files|::UnitResult::Ok -> { plan.product = BuildProduct::Package { name: "created" }; },
        |files|::UnitResult::Error { kind } -> refused(plan, kind)
    };
    machine refused(plan: @mutable BuildPlan, kind: |files|::ErrorKind) {
        match kind {
            |files|::ErrorKind::PermissionDenied -> { plan.product = BuildProduct::Package { name: "denied" }; },
            _ -> { plan.product = BuildProduct::Package { name: "unexpected_error" }; }
        };
    }
}"#).unwrap();
    run(granted, "denied");
    assert!(!host.join("generated").exists());
    let mut writable = DirectoryMappings::default();
    writable
        .grant(&host, "/grammar", DirectoryAccess::ReadWrite)
        .unwrap();
    run(writable, "created");
    assert!(host.join("generated").is_dir());
}

#[test]
fn directory_grants_leave_the_drivers_product_publication_and_root_imports_alone() {
    let target = TargetProfile::host_if_supported().unwrap();
    let build = format!(
        r#"use main.omg as app;
use helper.omg;
machine build(plan: @mutable BuildPlan) {{
    |helper|::select(plan);
    Build::bind(plan, {}::ProgramEntry, |app|::main);
}}"#,
        target.target_name()
    );
    let temporary_directory = project::stage(
        "build-mapping-publication",
        &[
            ("app/build.omg", &build),
            (
                "app/helper.omg",
                r#"public machine select(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "mapped" };
}"#,
            ),
            ("app/main.omg", "machine main() {}"),
            ("host/helper.omg", "not source"),
        ],
    );
    let application_directory = temporary_directory.path().join("app");
    let host = temporary_directory.path().join("host");
    let mapping = format!("{}::/out", host.display());
    let invoke = |arguments: &[&str]| {
        let output = project::omega(&application_directory, arguments);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    };
    let result = invoke(&[
        "build",
        "--build-directories-readonly",
        &mapping,
        "build.omg",
    ]);
    let published = result
        .lines()
        .find_map(|line| line.strip_prefix("published native output to "))
        .map(std::path::Path::new)
        .unwrap_or_else(|| panic!("{result}"));
    let expected_build_directory = application_directory.join("build").canonicalize().unwrap();
    let published = published.canonicalize().unwrap();
    assert!(
        published.starts_with(&expected_build_directory) && published.is_file(),
        "{result}"
    );
    let _ = invoke(&[
        "run",
        "--build-directories-readwrite",
        &mapping,
        "build.omg",
    ]);
    assert_eq!(fs::read_dir(&host).unwrap().count(), 1);
}

#[test]
fn initial_build_directory_mappings_isolate_mixed_grants_across_build_and_run() {
    let Some(target) = TargetProfile::host_if_supported() else {
        return;
    };
    let sdk = std::env::var_os("OMEGA_LIBRARY_ROOT")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| support::repository_root().join("source/library"));
    let system_path = sdk.join("system").to_string_lossy().replace('\\', "/");
    let temporary_directory = project::stage(
        "initial-build-mixed-isolation",
        &[
            ("build_ro/input", "R"),
            ("build_ro/helper.omg", "host decoy"),
            ("build_rw/existing", "E"),
            ("prod_ro/input", "P"),
            ("prod_rw/existing", "Q"),
        ],
    );
    let application_directory = temporary_directory.path().join("app");
    let build_read_only = temporary_directory.path().join("build_ro");
    let build_read_write = temporary_directory.path().join("build_rw");
    let product_read_only = temporary_directory.path().join("prod_ro");
    let product_read_write = temporary_directory.path().join("prod_rw");
    fs::create_dir(&application_directory).unwrap();

    // Stage 1 forwards its initial Build directory grants to stage 2 while
    // supplying `{system}` for both stage 2 and the final Product.
    let directory_forwarding_build_source = format!(
        r#"use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/authority/filesystem_authority.omg as authority;
use helper.omg;
machine build(plan: @mutable BuildPlan) {{
    let allowed: [BoundaryServiceReference; 4] = [
        Build::service::<|authority|::FilesystemContentRead>(plan),
        Build::service::<|authority|::FilesystemContentWrite>(plan),
        Build::service::<|authority|::FilesystemMetadataMutation>(plan),
        Build::service::<|authority|::FilesystemNamespaceMutation>(plan)
    ];
    let system: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "{system_path}" }});
    _ = |dependency|::add(plan, system, @allowed[..]);
    |helper|::configure_directories(plan);
    plan.product = BuildProduct::InterpretedBuild {{ entry: "configure.omg" }};
}}"#
    );
    let helper_forward = r#"public machine configure_directories(plan: @mutable BuildPlan) {
    plan.directories = Build::forward_readonly(plan.directories, "/ro", "/ro");
    plan.directories = Build::forward_readwrite(plan.directories, "/rw", "/rw");
}"#;
    let helper_default = r#"public machine configure_directories(plan: @mutable BuildPlan) {}"#;
    let directory_isolation_check_source = format!(
        r#"use main.omg as app;
use {{system}}/filesystem/filesystem.omg as files;
use {{system}}/filesystem/filesystem_host.omg as paths;

machine build(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {{
    mutable byte: [u8; 1] = [0u8];
    let ro_read: |files|::IoResult = blocks? |files|::Filesystem::read_all(
        "/ro/input" as + |paths|::Path, @mutable byte[..], 1u64);
    transition ro_read {{
        |files|::IoResult::Ok {{ count }} -> blocks? check_ro(plan, count, byte[0]),
        _ -> failed()
    }}
    machine check_ro(plan: @mutable BuildPlan, count: u64, value: u8) blocks? crashes? Trap terminates? {{
        transition count == 1u64 && value == 82u8 {{
            true -> blocks? check_ro_write_denied(plan),
            false -> failed()
        }}
    }}
    machine check_ro_write_denied(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {{
        let denied: |files|::UnitResult = blocks? |files|::Filesystem::write_all(
            "/ro/input" as + |paths|::Path, "X");
        transition denied {{
            |files|::UnitResult::Error {{ kind }} -> blocks? check_denied_then_write(plan, kind),
            |files|::UnitResult::Ok -> failed()
        }}
    }}
    machine check_denied_then_write(plan: @mutable BuildPlan, kind: |files|::ErrorKind) blocks? crashes? Trap terminates? {{
        transition kind {{
            |files|::ErrorKind::PermissionDenied -> blocks? write_rw(plan),
            _ -> failed()
        }}
    }}
    machine write_rw(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {{
        let written: |files|::UnitResult = blocks? |files|::Filesystem::write_all(
            "/rw/from_build" as + |paths|::Path, "B");
        transition written {{
            |files|::UnitResult::Ok -> blocks? check_product_hidden(plan),
            _ -> failed()
        }}
    }}
    machine check_product_hidden(plan: @mutable BuildPlan) blocks? crashes? Trap terminates? {{
        mutable hidden: [u8; 1] = [0u8];
        let prod: |files|::IoResult = blocks? |files|::Filesystem::read_all(
            "/prod_ro/input" as + |paths|::Path, @mutable hidden[..], 1u64);
        transition prod {{
            |files|::IoResult::Error {{ kind }} -> check_prod_denied(plan, kind),
            |files|::IoResult::Ok {{ count }} -> failed()
        }}
    }}
    machine check_prod_denied(plan: @mutable BuildPlan, kind: |files|::ErrorKind) crashes? Trap {{
        transition kind {{
            |files|::ErrorKind::PermissionDenied -> emit_product(plan),
            _ -> failed()
        }}
    }}
    machine emit_product(plan: @mutable BuildPlan) {{
        plan.product = BuildProduct::Application {{ name: "mixed_isolated" }};
        Build::bind(plan, {target}::ProgramEntry, |app|::main);
    }}
    machine failed() crashes Trap {{ crash Trap; }}
}}"#,
        target = target.target_name()
    );
    let main_source = "public machine main() {}";
    fs::write(
        application_directory.join("build.omg"),
        &directory_forwarding_build_source,
    )
    .unwrap();
    fs::write(application_directory.join("helper.omg"), helper_forward).unwrap();
    fs::write(
        application_directory.join("configure.omg"),
        &directory_isolation_check_source,
    )
    .unwrap();
    fs::write(application_directory.join("main.omg"), main_source).unwrap();

    let read_only_argument = format!("{}::/ro", build_read_only.display());
    let read_write_argument = format!("{}::/rw", build_read_write.display());
    let product_read_only_argument = format!("{}::/prod_ro", product_read_only.display());
    let product_read_write_argument = format!("{}::/prod_rw", product_read_write.display());

    // 1. Mixed access modes on `omega build` (read-only + read-write).
    let build_output = project::omega(
        &application_directory,
        &[
            "build",
            "--build-directories-readonly",
            &read_only_argument,
            "--build-directories-readwrite",
            &read_write_argument,
            "build.omg",
        ],
    );
    assert!(
        build_output.status.success(),
        "{}",
        String::from_utf8_lossy(&build_output.stderr)
    );
    assert_eq!(fs::read(build_read_only.join("input")).unwrap(), b"R");
    assert_eq!(fs::read(build_read_write.join("from_build")).unwrap(), b"B");

    // 2. Mixed access modes + Build isolation from Product `--run-directories-*` on `omega run`.
    fs::remove_file(build_read_write.join("from_build")).unwrap();
    let run_output = project::omega(
        &application_directory,
        &[
            "run",
            "--build-directories-readonly",
            &read_only_argument,
            "--build-directories-readwrite",
            &read_write_argument,
            "--run-directories-readonly",
            &product_read_only_argument,
            "--run-directories-readwrite",
            &product_read_write_argument,
            "build.omg",
        ],
    );
    assert!(
        run_output.status.success(),
        "{}",
        String::from_utf8_lossy(&run_output.stderr)
    );
    assert_eq!(fs::read(build_read_only.join("input")).unwrap(), b"R");
    assert_eq!(fs::read(build_read_write.join("from_build")).unwrap(), b"B");
    assert_eq!(fs::read(product_read_only.join("input")).unwrap(), b"P");
    assert_eq!(fs::read(product_read_write.join("existing")).unwrap(), b"Q");

    // 3. Default view without `--build-directories-*` denies `/ro/input` on both `build` and `run`.
    fs::write(application_directory.join("helper.omg"), helper_default).unwrap();
    for command in ["build", "run"] {
        let default_output = project::omega(&application_directory, &[command, "build.omg"]);
        assert!(
            !default_output.status.success(),
            "default view unexpectedly allowed /ro/input on `{command}`"
        );
    }
}
