//! Verify Build execution contexts and reuse rules under
//! `wiki/spec/build/scoped_execution.md#execution-contexts-and-reuse`:
//! - Build effects execute once per admitted context (across multiple targets and
//!   matching diamond dependencies) and run afresh across independent invocations.
//! - Matching targets share the checked source and portable program (Psi), while
//!   diverging portable programs cannot share one output file.
//! - Differing grants, source inputs, and execution profiles produce distinct
//!   contexts and never reuse a mismatched context.

#[path = "../../../../../tests/support/fixture_repository.rs"]
mod fixture_repository;

use artifacts::compile_timings::counters::source_build_execution_count;
use build_declarations::{BuildDeclaration, BuildDependencySource, DependencyPurpose, ProjectName};
use compiler::{Artifact, CompileRequest};
use package_compilation::BuildSnapshotRequest;
use package_manager::project::{BuildLibraryRequest, ProjectInput, RootBuildInputs, open_products};
use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMappings};
use platform_custody::temporary_directory::TemporaryDirectory;
use product_publication::CompletedProduct;
use semantic_vocabulary::dependency_reach::DependencyReach;
use std::fs;
use std::path::Path;
use std::sync::{Mutex, OnceLock};
use target::TargetProfile;

/// Global build-execution counter is process-wide; serialize tests that assert exact deltas.
static EXECUTION_COUNTER_LOCK: Mutex<()> = Mutex::new(());

fn configure_library() {
    static CONFIGURED: OnceLock<()> = OnceLock::new();
    CONFIGURED.get_or_init(|| {
        let library = fixture_repository::root().join("source/library");
        package_compilation::toolchain_library::configure(&library).unwrap();
    });
}

fn system_library_request() -> BuildLibraryRequest {
    let sdk = fixture_repository::root().join("source/library");
    BuildLibraryRequest {
        alias: ProjectName::parse("system").unwrap(),
        source: BuildDependencySource::Path(sdk.join("system").to_str().unwrap().to_owned()),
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
    }
}

fn write_package(root: &Path, name: &str, dependencies: &[&str]) {
    let dir = root.join(name);
    fs::create_dir_all(&dir).unwrap();
    let import = if dependencies.is_empty() {
        ""
    } else {
        "use {omega}/build/dependency.omg;\n"
    };
    let mut body = format!("    builder.product = BuildProduct::Package {{ name: \"{name}\" }};\n");
    for dependency in dependencies {
        body.push_str(&format!(
            "    _ = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: \"../{dependency}\" }}));\n"
        ));
    }
    fs::write(
        dir.join("build.omg"),
        format!("{import}machine build(builder: @mutable BuildPlan) {{\n{body}}}"),
    )
    .unwrap();
    fs::write(
        dir.join("main.omg"),
        "public machine value() -> u32 { 7u32 }",
    )
    .unwrap();
}

/// Multi-target Build effects execute once, matching targets share the checked
/// source and portable Psi, and diverging Psi cannot share one output file.
#[test]
fn multi_target_build_executes_once_and_shares_checked_source_and_psi() {
    let _guard = EXECUTION_COUNTER_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    configure_library();

    let scratch = TemporaryDirectory::create("multi-target-shared-psi", false).unwrap();
    let root = scratch.path();
    let targets = [
        TargetProfile::LinuxX64,
        TargetProfile::LinuxArm64,
        TargetProfile::MacosArm64,
    ];

    let write_build = |answer: u32| {
        fs::write(
            root.join("build.omg"),
            format!(
                r#"use {{omega}}/build/filesystem.omg as fs;
use main.omg as app;
machine build(plan: @mutable BuildPlan) blocks? {{
    _ = blocks? |fs|::write_all("generated.omg", "public machine answer() -> u32 {{ {answer}u32 }}");
    plan.product = BuildProduct::Application {{ name: "multi_target_shared" }};
    Build::bind(plan, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(plan, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(plan, macos_arm64::ProgramEntry, |app|::main);
}}"#
            ),
        )
        .unwrap();
    };
    write_build(42);
    fs::write(
        root.join("main.omg"),
        r#"use generated.omg;
public machine main() crashes? Trap {
    transition |generated|::answer() == 42u32 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}"#,
    )
    .unwrap();

    let snapshot = BuildSnapshotRequest::for_activation(false)
        .with_product_source_directory(Vec::new())
        .unwrap();
    let entry = root.join("build.omg");
    let before = source_build_execution_count();
    let products = open_products(
        ProjectInput::Staged(&entry),
        &targets,
        true,
        false,
        &root.join("out-first"),
        RootBuildInputs {
            snapshot: Some(snapshot.clone()),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(
        source_build_execution_count() - before,
        1,
        "a multi-target Build must execute its effects once for the admitted context"
    );

    let planned_x64 = products.select(TargetProfile::LinuxX64).unwrap();
    let planned_arm64 = products.select(TargetProfile::LinuxArm64).unwrap();
    let planned_macos = products.select(TargetProfile::MacosArm64).unwrap();
    assert!(
        std::ptr::eq(planned_x64, planned_arm64) && std::ptr::eq(planned_x64, planned_macos),
        "matching targets must share the same opened PlannedProduct"
    );

    // One ProductStage::publish checks the source once and feeds all three native targets.
    let stage = planned_x64.product_stage(&targets).unwrap();
    let mut advisories = Vec::new();
    let mut usage = Default::default();
    let mut timings = Default::default();
    let published = stage
        .publish(&mut advisories, &mut usage, &mut timings)
        .unwrap();
    let deployments = published.into_deployments(&targets);
    assert_eq!(deployments.len(), targets.len());
    for deployment in deployments {
        let output = deployment
            .with_program(Vec::new(), |program| {
                compiler::compile(
                    CompileRequest::Native {
                        program,
                        entry_memory: &[],
                    },
                    Default::default(),
                )
            })
            .unwrap()
            .unwrap();
        assert!(matches!(output.artifact, Artifact::Native(_)));
    }

    // Matching targets produce identical portable Psi and can share one output file.
    let psi_stage = planned_x64.product_stage(&targets).unwrap();
    let Artifact::Psi(psi_a) =
        compiler::compile(CompileRequest::Psi(psi_stage.source()), Default::default())
            .unwrap()
            .artifact
    else {
        panic!("expected published Psi");
    };
    let mut prod_a = CompletedProduct::from_published_psi(psi_a.clone()).unwrap();
    let mut prod_b = CompletedProduct::from_published_psi(psi_a.clone()).unwrap();
    let shared_path = root.join("shared.psi");
    CompletedProduct::save_shared_psi(&mut [&mut prod_a, &mut prod_b], &shared_path).unwrap();
    assert!(shared_path.is_file());

    // Negative twin: a compilation with different generated source produces
    // different portable Psi and cannot share one output file.
    write_build(43);
    let products_43 = open_products(
        ProjectInput::Staged(&entry),
        &targets,
        true,
        false,
        &root.join("out-second"),
        RootBuildInputs {
            snapshot: Some(snapshot),
            ..Default::default()
        },
    )
    .unwrap();
    let stage_43 = products_43
        .select(TargetProfile::LinuxX64)
        .unwrap()
        .product_stage(&targets)
        .unwrap();
    let Artifact::Psi(psi_43) =
        compiler::compile(CompileRequest::Psi(stage_43.source()), Default::default())
            .unwrap()
            .artifact
    else {
        panic!("expected published Psi");
    };
    let mut prod_42 = CompletedProduct::from_published_psi(psi_a).unwrap();
    let mut prod_43 = CompletedProduct::from_published_psi(psi_43).unwrap();
    let mismatch = CompletedProduct::save_shared_psi(
        &mut [&mut prod_42, &mut prod_43],
        &root.join("mismatched.psi"),
    )
    .expect_err("targets with different portable Psi must not share one output file");
    assert!(
        mismatch.contains("produce different Psi programs"),
        "{mismatch}"
    );
}

/// A diamond dependency graph executes each Build once per admitted context
/// across multiple targets and runs afresh on a second invocation.
#[test]
fn diamond_dependencies_execute_once_per_context_and_afresh_across_invocations() {
    let _guard = EXECUTION_COUNTER_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    configure_library();

    let scratch = TemporaryDirectory::create("diamond-context-reuse", false).unwrap();
    let root = scratch.path();
    write_package(root, "common", &[]);
    write_package(root, "left", &["common"]);
    write_package(root, "right", &["common"]);
    write_package(root, "client", &["left", "right"]);

    let entry = root.join("client/build.omg");
    let targets = [TargetProfile::LinuxX64, TargetProfile::LinuxArm64];

    let run = |out_name: &str| {
        let before = source_build_execution_count();
        let products = open_products(
            ProjectInput::File(&entry),
            &targets,
            true,
            false,
            &root.join(out_name),
            Default::default(),
        )
        .unwrap();
        assert_eq!(
            source_build_execution_count() - before,
            4,
            "client, left, right, and common must each execute once across matching contexts and targets"
        );
        targets.map(|target| {
            let inputs = products.select(target).unwrap().package_inputs().unwrap();
            let mut rows: Vec<_> = inputs
                .dependency_build_handoffs()
                .map(|row| {
                    assert_eq!(row.purpose(), DependencyPurpose::Product);
                    assert_eq!(row.target(), target);
                    (
                        inputs.package_name(row.package()).unwrap().to_owned(),
                        row.source_consumption_commitment(),
                    )
                })
                .collect();
            rows.sort();
            rows
        })
    };

    let first = run("out-1");
    let second = run("out-2");
    assert_eq!(
        first, second,
        "independent fresh invocations of identical inputs must produce identical handoffs"
    );
}

/// Differing delegated directory grants in a diamond produce distinct Build
/// executions (never reusing a mismatched grant context), while matching
/// directory grants reuse the single execution.
#[test]
fn differing_directory_grants_prevent_reuse_while_matching_grants_reuse() {
    let _guard = EXECUTION_COUNTER_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    configure_library();

    let Some(host) = TargetProfile::host_if_supported() else {
        return;
    };
    let scratch = TemporaryDirectory::create("differing-directory-grants", false).unwrap();
    let root = scratch.path();
    let dir_a = root.join("host_a");
    let dir_b = root.join("host_b");
    fs::create_dir_all(&dir_a).unwrap();
    fs::create_dir_all(&dir_b).unwrap();
    fs::write(dir_a.join("tag.txt"), b"A").unwrap();
    fs::write(dir_b.join("tag.txt"), b"B").unwrap();

    write_package(root, "shared", &[]);

    let write_parent = |name: &str, remap_from: Option<&str>| {
        let dir = root.join(name);
        fs::create_dir_all(&dir).unwrap();
        let dep_stmt = match remap_from {
            Some(from) => format!(
                r#"    let opts: DependencyOptions = |dependency|::remap_directory(builder, DependencyOptions {{}}, "{from}", "/data");
    _ = Build::dependency(builder, Source::Path {{ location: "../shared" }}, opts);"#
            ),
            None => r#"    _ = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "../shared" }));"#.to_owned(),
        };
        fs::write(
            dir.join("build.omg"),
            format!(
                r#"use {{omega}}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "{name}" }};
{dep_stmt}
}}"#
            ),
        )
        .unwrap();
        fs::write(dir.join("main.omg"), "public machine ok() -> u32 { 1u32 }").unwrap();
    };

    let app_dir = root.join("app");
    fs::create_dir_all(&app_dir).unwrap();
    fs::write(app_dir.join("main.omg"), "machine main() {}").unwrap();
    fs::write(
        app_dir.join("build.omg"),
        format!(
            r#"use {{omega}}/build/dependency.omg;
use main.omg;
machine build(builder: @mutable BuildPlan) {{
    let opts_a: DependencyOptions = |dependency|::remap_directory(builder, DependencyOptions {{}}, "/dir_a", "/dir_a");
    let opts_b: DependencyOptions = |dependency|::remap_directory(builder, DependencyOptions {{}}, "/dir_b", "/dir_b");
    _ = Build::dependency(builder, Source::Path {{ location: "../left" }}, opts_a);
    _ = Build::dependency(builder, Source::Path {{ location: "../right" }}, opts_b);
    builder.product = BuildProduct::Application {{ name: "app" }};
    Build::bind(builder, {}::ProgramEntry, |main|::main);
}}"#,
            host.target_name()
        ),
    )
    .unwrap();

    let mut root_dirs = DirectoryMappings::default();
    root_dirs
        .grant(&dir_a, "/dir_a", DirectoryAccess::ReadOnly)
        .unwrap();
    root_dirs
        .grant(&dir_b, "/dir_b", DirectoryAccess::ReadOnly)
        .unwrap();

    let run = |out_name: &str| {
        let before = source_build_execution_count();
        open_products(
            ProjectInput::Staged(&app_dir.join("build.omg")),
            &[host],
            true,
            false,
            &root.join(out_name),
            RootBuildInputs {
                snapshot: Some(
                    BuildSnapshotRequest::for_activation(false).with_directories(root_dirs.clone()),
                ),
                ..Default::default()
            },
        )
        .unwrap();
        source_build_execution_count() - before
    };

    // Case 1 (differing grants: /dir_a vs /dir_b): `shared` runs twice (5 total).
    write_parent("left", Some("/dir_a"));
    write_parent("right", Some("/dir_b"));
    assert_eq!(
        run("out-diff"),
        5,
        "differing directory grants must execute shared separately in each context"
    );

    // Case 2 (granted vs ungranted): `shared` runs twice (5 total).
    write_parent("left", Some("/dir_a"));
    write_parent("right", None);
    assert_eq!(
        run("out-one-ungranted"),
        5,
        "an ungranted registration must not reuse a granted registration's execution"
    );

    // Case 3 (positive twin: identical directory grants): `shared` runs once (4 total).
    fs::write(
        app_dir.join("build.omg"),
        format!(
            r#"use {{omega}}/build/dependency.omg;
use main.omg;
machine build(builder: @mutable BuildPlan) {{
    let opts_a: DependencyOptions = |dependency|::remap_directory(builder, DependencyOptions {{}}, "/dir_a", "/dir_a");
    _ = Build::dependency(builder, Source::Path {{ location: "../left" }}, opts_a);
    _ = Build::dependency(builder, Source::Path {{ location: "../right" }}, opts_a);
    builder.product = BuildProduct::Application {{ name: "app" }};
    Build::bind(builder, {}::ProgramEntry, |main|::main);
}}"#,
            host.target_name()
        ),
    )
    .unwrap();
    write_parent("left", Some("/dir_a"));
    write_parent("right", Some("/dir_a"));
    assert_eq!(
        run("out-matching"),
        4,
        "identical directory grants must reuse the single shared execution"
    );
}

/// Differing root directory grants and differing supplied Build library source
/// inputs produce distinct execution contexts and results.
#[test]
fn differing_root_grants_and_source_inputs_produce_distinct_contexts() {
    let _guard = EXECUTION_COUNTER_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    configure_library();

    let Some(host) = TargetProfile::host_if_supported() else {
        return;
    };
    let scratch = TemporaryDirectory::create("differing-root-grants-and-inputs", false).unwrap();
    let root = scratch.path();

    // 1. Differing root directory grants: host_a ("A") vs host_b ("B") vs ungranted.
    let dir_a = root.join("dir_a");
    let dir_b = root.join("dir_b");
    let pkg = root.join("pkg");
    fs::create_dir_all(&dir_a).unwrap();
    fs::create_dir_all(&dir_b).unwrap();
    fs::create_dir_all(&pkg).unwrap();
    fs::write(dir_a.join("tag.txt"), b"A").unwrap();
    fs::write(dir_b.join("tag.txt"), b"B").unwrap();
    fs::write(
        pkg.join("build.omg"),
        r#"use {system}/filesystem.omg as files;
use {system}/filesystem_host.omg as paths;
machine build(plan: @mutable BuildPlan) blocks? {
    let mutable data: [u8; 1] = [0u8];
    let read: |files|::IoResult = blocks? |files|::Filesystem::read_all(
        "/data/tag.txt" as + |paths|::Path, @mutable data[..], 1u64);
    transition read {
        |files|::IoResult::Ok { count } -> select(plan, count, data[0]),
        |files|::IoResult::Error { kind } -> refused(plan, kind)
    }
    machine select(plan: @mutable BuildPlan, count: u64, byte: u8) {
        transition count == 1u64 && byte == 65u8 {
            true -> set_a(plan),
            false -> check_b(plan, count, byte)
        }
    }
    machine check_b(plan: @mutable BuildPlan, count: u64, byte: u8) {
        transition count == 1u64 && byte == 66u8 {
            true -> set_b(plan),
            false -> set_other(plan)
        }
    }
    machine refused(plan: @mutable BuildPlan, kind: |files|::ErrorKind) {
        transition kind {
            |files|::ErrorKind::PermissionDenied -> set_denied(plan),
            _ -> set_other(plan)
        }
    }
    machine set_a(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "from_a" }; }
    machine set_b(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "from_b" }; }
    machine set_denied(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "denied" }; }
    machine set_other(plan: @mutable BuildPlan) { plan.product = BuildProduct::Package { name: "other" }; }
}"#,
    )
    .unwrap();

    let system = system_library_request();
    let run_with_dir = |grant_dir: Option<&Path>, out_name: &str| -> String {
        let mut dirs = DirectoryMappings::default();
        if let Some(path) = grant_dir {
            dirs.grant(path, "/data", DirectoryAccess::ReadOnly)
                .unwrap();
        }
        let products = open_products(
            ProjectInput::WithBuildLibraries {
                file: &pkg.join("build.omg"),
                libraries: std::slice::from_ref(&system),
            },
            &[host],
            true,
            false,
            &root.join(out_name),
            RootBuildInputs {
                snapshot: Some(BuildSnapshotRequest::for_activation(false).with_directories(dirs)),
                ..Default::default()
            },
        )
        .unwrap();
        let Some(BuildDeclaration::Package(package)) = &products
            .select(host)
            .unwrap()
            .evaluated()
            .configuration
            .project_declaration
        else {
            panic!("expected a package declaration");
        };
        package.name.as_str().to_owned()
    };

    assert_eq!(run_with_dir(Some(&dir_a), "out-a"), "from_a");
    assert_eq!(run_with_dir(Some(&dir_b), "out-b"), "from_b");
    assert_eq!(run_with_dir(None, "out-denied"), "denied");

    // 2. Differing supplied Build libraries under the same alias produce distinct
    // Build results and source commitments.
    for (dir_name, value) in [("kit_v1", 7u32), ("kit_v2", 8u32)] {
        let kit = root.join(dir_name);
        fs::create_dir_all(&kit).unwrap();
        fs::write(
            kit.join("build.omg"),
            format!(
                r#"machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Package {{ name: "{dir_name}" }};
}}"#
            ),
        )
        .unwrap();
        fs::write(
            kit.join("main.omg"),
            format!("public machine choose() -> u32 {{ {value}u32 }}"),
        )
        .unwrap();
    }
    let consumer = root.join("consumer");
    fs::create_dir_all(&consumer).unwrap();
    fs::write(
        consumer.join("build.omg"),
        r#"use {kit}/main.omg as kit;
machine build(builder: @mutable BuildPlan) {
    transition |kit|::choose() == 7u32 {
        true -> seven(builder),
        false -> eight(builder)
    }
    machine seven(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "selected_seven" };
    }
    machine eight(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Package { name: "selected_eight" };
    }
}"#,
    )
    .unwrap();

    let run_with_kit = |kit_dir: &str, out_name: &str| -> String {
        let lib = BuildLibraryRequest {
            alias: ProjectName::parse("kit").unwrap(),
            source: BuildDependencySource::Path(root.join(kit_dir).to_str().unwrap().to_owned()),
            max_reach: Default::default(),
        };
        let products = open_products(
            ProjectInput::WithBuildLibraries {
                file: &consumer.join("build.omg"),
                libraries: std::slice::from_ref(&lib),
            },
            &[host],
            true,
            false,
            &root.join(out_name),
            Default::default(),
        )
        .unwrap();
        let Some(BuildDeclaration::Package(package)) = &products
            .select(host)
            .unwrap()
            .evaluated()
            .configuration
            .project_declaration
        else {
            panic!("expected package");
        };
        package.name.as_str().to_owned()
    };

    assert_eq!(run_with_kit("kit_v1", "out-kit-1"), "selected_seven");
    assert_eq!(run_with_kit("kit_v2", "out-kit-2"), "selected_eight");
}

/// Execution-profile and target-context validation accepts matching
/// `(purpose, target, build_execution_profile)` tuples and rejects mismatched
/// execution profiles, mismatched targets, and Build-purpose compilations whose
/// target differs from the admitted build execution profile.
#[test]
fn execution_profile_and_target_context_validation_enforces_dependency_rules() {
    let _guard = EXECUTION_COUNTER_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    configure_library();

    let Some(host) = TargetProfile::host_if_supported() else {
        return;
    };
    let (product_target, other_target) = match host {
        TargetProfile::LinuxX64 => (TargetProfile::LinuxArm64, TargetProfile::MacosArm64),
        TargetProfile::LinuxArm64 => (TargetProfile::LinuxX64, TargetProfile::MacosArm64),
        TargetProfile::MacosArm64 => (TargetProfile::LinuxX64, TargetProfile::LinuxArm64),
        _ => (TargetProfile::LinuxX64, TargetProfile::LinuxArm64),
    };
    assert_ne!(host, product_target);
    assert_ne!(host, other_target);
    assert_ne!(product_target, other_target);

    let scratch = TemporaryDirectory::create("execution-profile-context", false).unwrap();
    let root = scratch.path();
    write_package(root, "kit", &[]);
    write_package(root, "runtime", &[]);

    let app = root.join("app");
    fs::create_dir_all(&app).unwrap();
    fs::write(app.join("main.omg"), "machine main() {}").unwrap();
    fs::write(
        app.join("build.omg"),
        format!(
            r#"use {{kit}}/main.omg as kit;
use {{omega}}/build/dependency.omg;
use main.omg;
machine build(builder: @mutable BuildPlan) {{
    let _v: u32 = |kit|::value();
    _ = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: "../runtime" }}));
    builder.product = BuildProduct::Application {{ name: "cross_app" }};
    Build::bind(builder, {}::ProgramEntry, |main|::main);
}}"#,
            product_target.target_name()
        ),
    )
    .unwrap();

    let lib = BuildLibraryRequest {
        alias: ProjectName::parse("kit").unwrap(),
        source: BuildDependencySource::Path(root.join("kit").to_str().unwrap().to_owned()),
        max_reach: Default::default(),
    };
    let products = open_products(
        ProjectInput::WithBuildLibraries {
            file: &app.join("build.omg"),
            libraries: std::slice::from_ref(&lib),
        },
        &[product_target],
        true,
        false,
        &root.join("out"),
        Default::default(),
    )
    .unwrap();

    let inputs = products
        .select(product_target)
        .unwrap()
        .package_inputs()
        .unwrap();

    // Product dependency handoff targets `product_target` under `host` execution profile;
    // Build dependency handoff targets `host` (the admitted execution profile, not `product_target`).
    let mut saw_product_dep = false;
    let mut saw_build_dep = false;
    for handoff in inputs.dependency_build_handoffs() {
        assert_eq!(handoff.build_execution_profile(), Some(host));
        match handoff.purpose() {
            DependencyPurpose::Product => {
                assert_eq!(handoff.target(), product_target);
                saw_product_dep = true;
            }
            DependencyPurpose::Build => {
                assert_eq!(handoff.target(), host);
                saw_build_dep = true;
            }
        }
    }
    assert!(saw_product_dep, "expected Product dependency handoff");
    assert!(saw_build_dep, "expected Build dependency handoff");

    // Positive twin: exact matching product target and host build execution profile.
    inputs
        .validate_execution_context(Some(product_target), Some(host))
        .expect("matching product target and execution profile must pass");

    // Negative twin 1: mismatched build execution profile must refuse.
    let profile_err = inputs
        .validate_execution_context(Some(product_target), Some(other_target))
        .expect_err(
            "handoffs produced under host profile must refuse a different execution profile",
        );
    assert!(
        profile_err.iter().any(|d| {
            d.refusal_kind
                == Some(diagnostics::RefusalKind::Build(
                    diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                ))
        }),
        "{profile_err:?}"
    );

    // Negative twin 2: mismatched product target must refuse.
    let target_err = inputs
        .validate_execution_context(Some(other_target), Some(host))
        .expect_err("handoffs produced for product_target must refuse a different target");
    assert!(
        target_err.iter().any(|d| {
            d.refusal_kind
                == Some(diagnostics::RefusalKind::Build(
                    diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                ))
        }),
        "{target_err:?}"
    );

    // Negative twin 3: relabeling Product-purpose dependency handoffs as Build-purpose must refuse.
    let relabel_err = inputs
        .clone()
        .with_compilation_purpose(DependencyPurpose::Build)
        .expect_err("Product-purpose dependency handoffs cannot be relabeled as Build-purpose");
    assert!(
        relabel_err.iter().any(|d| {
            d.refusal_kind
                == Some(diagnostics::RefusalKind::Build(
                    diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                ))
        }),
        "{relabel_err:?}"
    );

    // Positive + negative twin for Build-purpose compilation: target must equal
    // the admitted build execution profile (`host`), never `product_target`.
    let kit_products = open_products(
        ProjectInput::File(&root.join("kit/build.omg")),
        &[host],
        true,
        false,
        &root.join("out-kit"),
        Default::default(),
    )
    .unwrap();
    let kit_build_inputs = kit_products
        .select(host)
        .unwrap()
        .package_inputs()
        .unwrap()
        .clone()
        .with_compilation_purpose(DependencyPurpose::Build)
        .unwrap();
    kit_build_inputs
        .validate_execution_context(Some(host), Some(host))
        .expect(
            "Build-purpose compilation targeting the admitted build execution profile must pass",
        );
    let purpose_err = kit_build_inputs
        .validate_execution_context(Some(product_target), Some(host))
        .expect_err(
            "Build-purpose compilation requires target == admitted build execution profile",
        );
    assert!(
        purpose_err.iter().any(|d| {
            d.refusal_kind
                == Some(diagnostics::RefusalKind::Build(
                    diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                ))
        }),
        "{purpose_err:?}"
    );
}
