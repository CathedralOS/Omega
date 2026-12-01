//! End-to-end acceptance tests for ordinary library packages:
//! - A package needing no `system` checks and publishes against a core-only
//!   toolchain library (no `system/` directory on disk) with full entry-contract
//!   checking.
//! - Selecting an alternate compatible `system` revision (at any path and under
//!   any declared name) uses that exact dependency for its target entry contract
//!   with zero bundled-source mixing (`SourceOrigin::ToolchainContract` absent).
//! - An impostor package named `system` with a tampered contract closure
//!   receives no package-owned entry-contract custody.

#[path = "../../../../../tests/support/fixture_repository.rs"]
mod fixture_repository;

use compiler::{Artifact, CompileRequest};
use package_compilation::{
    BuildDeclarationKind, PackageCompilationInputs, PackageDependencyBinding, PackageSourceBinding,
};
use package_manager::{
    operations::begin_local_project_preparation,
    project::{ProjectInput, open_products},
};
use platform_custody::temporary_directory::TemporaryDirectory;
use project_build::{PlanningRequest, PlanningSources, interpret, prepare};
use source_admission::SourceOrigin;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use target::TargetProfile;

fn copy_dir_recursive(src: &Path, dst: &Path) {
    fs::create_dir_all(dst).unwrap();
    for entry in fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let ty = entry.file_type().unwrap();
        let target = dst.join(entry.file_name());
        if ty.is_dir() {
            copy_dir_recursive(&entry.path(), &target);
        } else if ty.is_file() {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

fn core_only_library() -> &'static Path {
    static LIB: OnceLock<(TemporaryDirectory, PathBuf)> = OnceLock::new();
    let (_, root) = LIB.get_or_init(|| {
        let dir = TemporaryDirectory::create("core-only-toolchain-library", false).unwrap();
        let root = dir.path().canonicalize().unwrap();
        let repo_lib = fixture_repository::root().join("source/library");
        copy_dir_recursive(&repo_lib.join("core"), &root.join("core"));
        copy_dir_recursive(&repo_lib.join("build"), &root.join("build"));
        assert!(
            !root.join("system").exists(),
            "core-only library must not contain a system directory"
        );
        package_compilation::toolchain_library::configure(&root).unwrap();
        (dir, root)
    });
    root.as_path()
}

#[test]
fn package_needing_no_system_checks_and_publishes_without_installed_system() {
    let library = core_only_library();
    assert!(!library.join("system").exists());

    let project = TemporaryDirectory::create("core-only-app", false).unwrap();
    let main = project.path().canonicalize().unwrap().join("main.omg");
    fs::write(&main, "machine main() {}").unwrap();

    let targets = [TargetProfile::LinuxX64, TargetProfile::MacosArm64];
    let acquired = begin_local_project_preparation(&main, &targets, true)
        .unwrap()
        .acquire_root()
        .unwrap();
    let evaluation = prepare(
        PlanningRequest {
            root: &main,
            sources: PlanningSources::Captured(acquired.source_capture()),
            execution: Default::default(),
            artifact_only: false,
        },
        Default::default(),
        Default::default(),
    )
    .unwrap();
    let stage = interpret(evaluation, &mut ()).unwrap();
    let product = stage.open_product(None).unwrap();
    let planned = product.product_stage(&targets).unwrap();

    let Artifact::Psi(published) =
        compiler::compile(CompileRequest::Psi(planned.source()), Default::default())
            .unwrap()
            .artifact
    else {
        panic!("expected portable Psi artifact");
    };
    let module = published.semantic_module();
    for profile in targets {
        let contract = module
            .program_entry_contract(profile.target_name())
            .unwrap();
        assert_eq!(
            contract.physical_source_digest,
            *target::entry_contract::exact_physical_contract_package_source_digest(
                profile
                    .program_entry_slot()
                    .physical_contract_package
                    .unwrap()
            )
            .as_bytes()
        );
    }
}

#[test]
fn alternate_compatible_system_revision_supplies_entry_contract_without_bundled_mixing() {
    let library = core_only_library();
    assert!(!library.join("system").exists());

    let workspace = TemporaryDirectory::create("alt-system-workspace", false).unwrap();
    let base = workspace.path().canonicalize().unwrap();

    // Create an alternate compatible OS package at a non-bundled path with a
    // different package name and a custom ordinary declaration.
    let alt_os = base.join("vendor/custom-os-rev2");
    fs::create_dir_all(alt_os.join("targets/linux_x86_64")).unwrap();
    let repo_system = fixture_repository::root().join("source/library/system");
    for rel in [
        "calling.omg",
        "entry_shapes.omg",
        "targets/linux_x86_64/entry.omg",
    ] {
        fs::copy(repo_system.join(rel), alt_os.join(rel)).unwrap();
    }
    fs::write(
        alt_os.join("console.omg"),
        "public const CUSTOM_REVISION: u32 = 7u32;\n",
    )
    .unwrap();
    fs::write(
        alt_os.join("build.omg"),
        "machine build(builder: @mutable BuildPlan) {\n    \
         builder.product = BuildProduct::Package { name: \"custom_os\" };\n}\n",
    )
    .unwrap();

    // Application depending on `custom_os` and binding linux_x86_64::ProgramEntry.
    let app = base.join("app");
    fs::create_dir_all(&app).unwrap();
    fs::write(
        app.join("build.omg"),
        "use {omega}/build/dependency.omg;\n\
         machine build(builder: @mutable BuildPlan) {\n    \
             builder.product = BuildProduct::Application { name: \"alt_app\" };\n    \
             _ = Build::dependency(\n        \
                 builder,\n        \
                 |dependency|::from_source(Source::Path { location: \"../vendor/custom-os-rev2\" }),\n    \
             );\n    \
             Build::bind(builder, linux_x86_64::ProgramEntry, start);\n\
         }\n",
    )
    .unwrap();
    fs::write(
        app.join("main.omg"),
        "use {custom_os}/console.omg as console;\n\
         machine check_rev() -> u32 {\n    \
             |console|::CUSTOM_REVISION\n\
         }\n\
         machine start() {\n    \
             _ = check_rev();\n\
         }\n",
    )
    .unwrap();

    let products = open_products(
        ProjectInput::File(&app.join("build.omg")),
        &[TargetProfile::LinuxX64],
        true,
        false,
        &base.join("out"),
        Default::default(),
    )
    .unwrap();
    let product = products.select(TargetProfile::LinuxX64).unwrap();
    let inputs = product.package_inputs().unwrap();
    let alt_id = inputs
        .packages()
        .find_map(|(id, path)| (path == alt_os).then_some(id))
        .expect("custom_os must be in the resolved package graph");

    // Zero bundled-source mixing: no ToolchainContract files were admitted,
    // and the Linux entry contract belongs to `custom_os` under SourceOrigin::User.
    assert!(
        product
            .source()
            .parsed
            .files
            .selected_files()
            .all(|file| file.origin != SourceOrigin::ToolchainContract),
        "alternate compatible package must supply the entry contract without ToolchainContract mixing"
    );
    assert!(
        product.source().parsed.files.selected_files().any(|file| {
            file.path == alt_os.join("targets/linux_x86_64/entry.omg")
                && file.package_identity == Some(alt_id)
                && file.origin == SourceOrigin::User
        }),
        "expected linux_x86_64/entry.omg owned by the resolved custom_os package"
    );

    let planned = product.product_stage(&[TargetProfile::LinuxX64]).unwrap();
    let Artifact::Psi(published) =
        compiler::compile(CompileRequest::Psi(planned.source()), Default::default())
            .unwrap()
            .artifact
    else {
        panic!("expected portable Psi artifact");
    };
    let module = published.semantic_module();
    let contract = module.program_entry_contract("linux_x86_64").unwrap();
    assert_eq!(
        contract.physical_source_digest,
        *target::entry_contract::exact_physical_contract_package_source_digest(
            target::ProgramEntryPhysicalContractPackage::LinuxX86_64
        )
        .as_bytes()
    );

    // Negative twin: tampering with a helper in a package named `system`
    // denies package-owned entry-contract custody.
    let impostor = base.join("vendor/impostor-system");
    fs::create_dir_all(impostor.join("targets/linux_x86_64")).unwrap();
    fs::copy(
        repo_system.join("calling.omg"),
        impostor.join("calling.omg"),
    )
    .unwrap();
    fs::copy(
        repo_system.join("targets/linux_x86_64/entry.omg"),
        impostor.join("targets/linux_x86_64/entry.omg"),
    )
    .unwrap();
    fs::write(impostor.join("entry_shapes.omg"), "// tampered\n").unwrap();
    fs::write(
        impostor.join("build.omg"),
        "machine build(builder: @mutable BuildPlan) {\n    \
         builder.product = BuildProduct::Package { name: \"system\" };\n}\n",
    )
    .unwrap();
    let app_capture =
        begin_local_project_preparation(&app.join("build.omg"), &[TargetProfile::LinuxX64], true)
            .unwrap()
            .acquire_root()
            .unwrap();
    let impostor_capture = begin_local_project_preparation(
        &impostor.join("build.omg"),
        &[TargetProfile::LinuxX64],
        true,
    )
    .unwrap()
    .acquire_root()
    .unwrap();
    let app_id = semantic_vocabulary::PackageKeyIdentity::from_digest([61; 32]).unwrap();
    let impostor_id = semantic_vocabulary::PackageKeyIdentity::from_digest([63; 32]).unwrap();
    let impostor_inputs = PackageCompilationInputs::new(
        app_id,
        BuildDeclarationKind::Application,
        vec![
            PackageSourceBinding::new(app_id, "alt_app", app)
                .with_captured_source(app_capture.source_capture().tree().clone())
                .unwrap(),
            PackageSourceBinding::new(impostor_id, "system", impostor)
                .with_captured_source(impostor_capture.source_capture().tree().clone())
                .unwrap(),
        ],
        vec![PackageDependencyBinding::new(app_id, "system", impostor_id)],
    )
    .unwrap();
    let targets = package_compilation::source_imports::source_targets(
        Some(&impostor_inputs),
        &[TargetProfile::LinuxX64],
    )
    .unwrap();
    assert_eq!(
        targets[0].entry_contract.as_ref().unwrap().package_owner,
        None,
        "a package named `system` with a tampered contract closure must not receive package entry custody"
    );
}
