// End-to-end checks that `BuildDeclarations` queries resolve Product paths in the issuing Build
// file's package scope and never leak Build-scope aliases.

use super::{build_manifest, project, support};
use std::path::Path;

/// Supply an external Build library under `alias` at invocation, compile the Product its Build
/// selects to Psi, and save it under `output_directory`. Returns `(psi_path, manifest_identity)`.
fn supplied_product(
    root: &Path,
    alias: &str,
    library_path: &str,
    target_profile: target::TargetProfile,
    output_directory: &Path,
) -> Result<(std::path::PathBuf, String), String> {
    use compiler::{Artifact, CompileRequest};
    use package_compilation::build_declarations::{BuildDependencySource, ProjectName};
    use package_manager::project::{BuildLibraryRequest, ProjectInput, open_products};
    use product_publication::CompletedProduct;

    package_compilation::toolchain_library::configure(&project::library_root_directory())?;
    let libraries = [BuildLibraryRequest {
        max_reach: Default::default(),
        alias: ProjectName::parse(alias).unwrap(),
        source: BuildDependencySource::Path(library_path.into()),
    }];
    let products = open_products(
        ProjectInput::WithBuildLibraries {
            file: &root.join("build.omg"),
            libraries: &libraries,
        },
        &[target_profile],
        true,
        false,
        &output_directory.join("build"),
        Default::default(),
    )
    .map_err(|errors| format!("{errors:?}"))?;
    let product = products
        .select(target_profile)
        .map_err(|errors| format!("{errors:?}"))?;
    let stage = product
        .product_stage(&[target_profile])
        .map_err(|errors| format!("{errors:?}"))?;
    let proof_session = compiler::ProofSession::new(compiler_identity::compiler_identity(), None);
    let compiled = compiler::compile(
        CompileRequest::Psi(stage.source()),
        compiler::CompileOptions {
            proof_session: Some(&proof_session),
            ..Default::default()
        },
    )
    .map_err(|errors| format!("{errors:?}"))?;
    let Artifact::Psi(artifact) = compiled.artifact else {
        panic!("requested Psi");
    };
    let mut published = CompletedProduct::from_published_psi(artifact)?;
    let psi_path = output_directory.join("program.psi");
    CompletedProduct::save_shared_psi(&mut [&mut published], &psi_path)?;
    let manifest_identity = published
        .artifact()
        .unwrap()
        .manifest()
        .identity()
        .to_string();
    Ok((psi_path, manifest_identity))
}

/// Supply the external Build library and exercise the entry it binds, both through the
/// interpreter and by launching the compiled executable.
fn run_with_kit(
    root: &Path,
    library_path: &str,
    target_profile: target::TargetProfile,
) -> Result<(), String> {
    let output_directory = project::stage("supplied-query-product", &[]);
    let (psi_path, manifest_identity) = supplied_product(
        root,
        "kit",
        library_path,
        target_profile,
        output_directory.path(),
    )?;
    let psi_text = psi_path.to_str().unwrap();
    for (label, arguments) in [
        (
            "run",
            vec!["run", "--trusted-artifact", &manifest_identity, psi_text],
        ),
        (
            "compile",
            vec!["--trusted-artifact", &manifest_identity, psi_text],
        ),
    ] {
        let output = project::observe(root, &arguments);
        if !output.status.success() {
            return Err(format!("{label}: {}", project::combined_output(&output)));
        }
    }
    Ok(())
}

#[test]
fn an_evaluated_product_locator_uses_the_alias_in_its_issuing_file() {
    let build_source = "use main.omg as selected;\n\
use main.omg as unused;\n\
machine locator() -> @[u8] { \"|selected|::Table\" }\n\
machine build(builder: @mutable BuildPlan) {\n\
    builder.product = BuildProduct::Package { name: \"locator\" };\n\
    let schema: ProductTypeSchema = BuildDeclarations::schema(@builder.declarations, locator());\n\
    _ = ProductTypeSchema::path(@schema);\n\
}";
    let (_, report) = project::stage_and_assert_omega_succeeds(
        "computed-product-locator",
        &[
            ("main.omg", "public data Table { value: u8; }"),
            ("build.omg", build_source),
        ],
        &["--check", "build.omg"],
    );
    assert!(
        report.matches("unused file import `unused`").count() == 1
            && !report.contains("unused file import `selected`"),
        "{report}"
    );
}

// `BuildDeclarations::entry` reads its path in the issuing Build source's
// package scope (`wiki/spec/build/scoped_execution.md`): a Product dependency
// alias names a public declaration there, while a Build-scope library under the
// same alias grants nothing to the Product.
#[test]
fn an_entry_described_through_a_product_dependency_alias_compiles() {
    let fixture_directory =
        project::fixture_directory("build/pass/product_entry_query_product_scope_alias");
    project::assert_omega_succeeds(&fixture_directory, &["--check", "main.omg"]);
}

#[test]
fn an_entry_asked_through_a_build_scope_alias_names_nothing() {
    let fixture_directory =
        project::workspace_fixture_directory("build/fail/product_entry_query_build_scope_alias");
    let output_directory = project::stage("build-scope-query", &[]);
    let diagnostic = supplied_product(
        &fixture_directory,
        "support",
        fixture_directory.join("helper").to_str().unwrap(),
        target::TargetProfile::WindowsX64,
        output_directory.path(),
    )
    .expect_err("a Build library grants no Product selection scope");
    // The root's own private `launch` shares the leaf name, so the refusal
    // reports a declaration that is not visible through this path.
    assert!(
        diagnostic.contains(
            "product entry `|setup|::launch` is not a product declaration visible from this build occurrence's package"
        ),
        "{diagnostic}"
    );
}

#[test]
fn a_build_calls_its_supplied_kit_and_queries_the_products_kit() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target_name = host_profile.target_name();
    let build_source = format!(
        "use {{kit}}/main.omg as kit;\n\
use {{omega}}/build/dependency.omg;\n\
machine build(builder: @mutable BuildPlan) suspends? {{\n\
    builder.product = BuildProduct::Application {{ name: \"dual_alias\" }};\n\
    mutable deployed: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"runtime\" }});\n\
    |dependency|::with_alias(@mutable deployed, \"kit\");\n\
    let registration: DependencyRegistration = Build::dependency(builder, deployed);\n\
    suspends? Build::prepare_dependency(builder, registration);\n\
    let seven: i32 = |kit|::choose();\n\
    transition seven == 7 {{ true -> bind_entry(builder), _ -> wrong(builder) }}\n\
    machine bind_entry(builder: @mutable BuildPlan) {{\n\
        Build::bind(builder, {target_name}::ProgramEntry, entry(builder, \"{target_name}::ProgramEntry\"));\n\
    }}\n\
    machine wrong(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Application {{ name: \"wrong\" }}; }}\n\
}}\n\
machine entry(builder: @mutable BuildPlan, slot: @[u8]) -> ProductEntryRef {{\n\
    BuildDeclarations::entry(@builder.declarations, \"|kit|::launch\", slot)\n\
}}\n"
    );
    let scratch_directory = project::stage(
        "shared-query-alias",
        &[
            ("tools/main.omg", "public machine choose() -> i32 { 7 }"),
            (
                "tools/build.omg",
                &build_manifest::package_manifest("tools", "", ""),
            ),
            ("runtime/main.omg", "public machine launch() {}"),
            (
                "runtime/build.omg",
                &build_manifest::package_manifest("runtime", "", ""),
            ),
            ("main.omg", "machine main() {}"),
            ("build.omg", &build_source),
        ],
    );
    let root = scratch_directory.path();
    run_with_kit(root, "tools", host_profile).unwrap();

    project::write(
        root,
        &[("tools/main.omg", "public machine choose() -> i32 { 8 }")],
    );
    let diagnostic = run_with_kit(root, "tools", host_profile).unwrap_err();
    // `choose` now returns 8, so the Build takes `wrong` and binds no entry.
    assert!(
        diagnostic.contains("has no unique checked entry contract"),
        "{diagnostic}"
    );

    project::write(
        root,
        &[
            ("tools/main.omg", "public machine choose() -> i32 { 7 }"),
            ("runtime/main.omg", "machine launch() {}"),
        ],
    );
    let diagnostic = run_with_kit(root, "tools", host_profile).unwrap_err();
    assert!(
        diagnostic
            .contains("product entry `|kit|::launch` is not a product declaration visible from"),
        "{diagnostic}"
    );
}

#[test]
fn a_query_issued_by_a_generated_build_helper_keeps_its_source() {
    let Some(host_profile) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let target_name = host_profile.target_name();
    let configure_source = format!(
        "use {{kit}}/generated.omg as selector;\n\
use {{omega}}/build/dependency.omg;\n\
machine build(builder: @mutable BuildPlan) suspends? {{\n\
    builder.product = BuildProduct::Application {{ name: \"generated_query\" }};\n\
    mutable product_request: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"vendor\" }});\n\
    |dependency|::with_alias(@mutable product_request, \"kit\");\n\
    let for_product: DependencyRegistration = |dependency|::add(builder, product_request);\n\
    suspends? Build::prepare_dependency(builder, for_product);\n\
    Build::bind(builder, {target_name}::ProgramEntry, |selector|::select(builder, \"{target_name}::ProgramEntry\"));\n\
}}\n"
    );
    let scratch_directory = project::stage(
        "generated-query-author",
        &[
            (
                "build.omg",
                "use {omega}/build/dependency.omg;\n\
machine build(plan: @mutable BuildPlan) {\n\
    mutable kit: DependencyDescription = |dependency|::from_source(Source::Path { location: \"vendor\" });\n\
    |dependency|::with_alias(@mutable kit, \"kit\");\n\
    _ = |dependency|::add(plan, kit);\n\
    plan.product = BuildProduct::InterpretedBuild { entry: \"configure.omg\" };\n\
}",
            ),
            (
                "vendor/asset.txt",
                "use main.omg as product;\n\
public machine select(builder: @mutable BuildPlan, slot: @[u8]) -> ProductEntryRef {\n\
    BuildDeclarations::entry(@builder.declarations, \"|product|::launch\", slot)\n\
}",
            ),
            (
                "vendor/finish.template",
                &build_manifest::package_manifest("kit", "", ""),
            ),
            ("vendor/main.omg", "public machine launch() {}"),
            (
                "main.omg",
                "use {kit}/main.omg as kit;\n\
machine main() { |kit|::launch(); }\n\
public machine launch() crashes Trap { crash Trap; }",
            ),
            ("configure.omg", &configure_source),
        ],
    );
    let root = scratch_directory.path();
    let generator_path = support::repository_root().join(
        "source-rust/subsystems/compiler/tests/fixtures/build/pass/captured_source_generated_constant/build.omg",
    );
    std::fs::copy(generator_path, root.join("vendor/build.omg")).unwrap();
    let run_output = project::omega(root, &["run", "build.omg"]);
    assert!(
        run_output.status.success() && run_output.stdout.is_empty() && run_output.stderr.is_empty(),
        "{run_output:?}"
    );
    let native_output = project::build_and_run(root, &["build.omg"]);
    assert!(native_output.status.success(), "{native_output:?}");
}
