// End-to-end checks that `Build::await_provider` installs a named implementation from a supplied
// Build library, enforces visibility even in untaken arms, and survives dependency waits.

use super::{build_manifest, project};
use diagnostics::Diagnostic;
use package_compilation::build_declarations::{BuildDependencySource, ProjectName};
use package_manager::project::{BuildLibraryRequest, ProjectInput, open_products};
use std::path::PathBuf;
use target::TargetProfile;

/// The refusal of the `wrong_backing` arm, which binds only a UEFI entry.
const WRONG_BACKING: &str =
    "selected target `linux_x86_64` has no bound required root slot `linux_x86_64::ProgramEntry`";

fn readiness_fixture() -> PathBuf {
    project::workspace_fixture_directory("build/pass/explicit_provider_readiness_exit")
}

fn build_for(backing_name: &str) -> String {
    let source = std::fs::read_to_string(readiness_fixture().join("build.omg")).unwrap();
    assert!(source.contains("|backing|::TestImage"));
    source.replace(
        "|backing|::TestImage",
        &format!("|backing|::{backing_name}"),
    )
}

fn check(build_source: &str) -> Result<(), Vec<Diagnostic>> {
    let backing_source =
        std::fs::read_to_string(readiness_fixture().join("backing/main.omg")).unwrap();
    check_with_vendor(build_source, &[("main.omg", &backing_source)])
}

/// Check `build_source` against a supplied library holding `modules`, each a path under the
/// library root and its text.
fn check_with_vendor(
    build_source: &str,
    vendor_modules: &[(&str, &str)],
) -> Result<(), Vec<Diagnostic>> {
    package_compilation::toolchain_library::configure(&project::library_root_directory()).unwrap();
    let scratch_directory = project::stage("supplied-provider-readiness", &[]);
    let app_root = scratch_directory.path().join("app");
    let vendor_root = app_root.join("vendor");
    std::fs::create_dir_all(&vendor_root).unwrap();
    std::fs::copy(
        readiness_fixture().join("backing/build.omg"),
        vendor_root.join("build.omg"),
    )
    .unwrap();
    project::write(&vendor_root, vendor_modules);
    std::fs::copy(
        readiness_fixture().join("main.omg"),
        app_root.join("main.omg"),
    )
    .unwrap();
    let entry_path = app_root.join("build.omg");
    std::fs::write(&entry_path, build_source).unwrap();

    // An unregistered directory under the root is ordinary product source,
    // so the `product` package is staged only for a Build that registers it.
    if build_source.contains(r#"location: "product""#) {
        project::write(
            &app_root.join("product"),
            &[
                (
                    "build.omg",
                    &build_manifest::package_manifest("product", "", ""),
                ),
                ("main.omg", "public data Item {}"),
            ],
        );
    }

    let libraries = [BuildLibraryRequest {
        max_reach: Default::default(),
        alias: ProjectName::parse("images").unwrap(),
        source: BuildDependencySource::Path("vendor".into()),
    }];
    let target_profile = TargetProfile::LinuxX64;
    let products = open_products(
        ProjectInput::WithBuildLibraries {
            file: &entry_path,
            libraries: &libraries,
        },
        &[target_profile],
        true,
        false,
        &scratch_directory.path().join("out"),
        Default::default(),
    )?;
    products
        .select(target_profile)?
        .product_stage(&[target_profile])?
        .check(target_profile, &mut Default::default())?;
    Ok(())
}

fn assert_refused_with(result: Result<(), Vec<Diagnostic>>, expected_fragment: &str) {
    let errors = result.expect_err("the Build must be refused");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains(expected_fragment)),
        "{errors:?}"
    );
}

#[test]
fn a_build_waits_for_its_named_provider_and_calls_through_it() {
    check(&build_for("TestImage")).unwrap();
}

#[test]
fn the_call_after_the_wait_goes_through_the_provider_the_build_named() {
    // `OtherImage` reports 128, so the Build takes `wrong_backing`, which binds no Linux entry.
    assert_refused_with(check(&build_for("OtherImage")), WRONG_BACKING);
}

#[test]
fn a_backing_declared_in_a_module_no_entry_imports_is_installed() {
    // The library's entry is empty, so nothing but the Build's own import reaches the module
    // that declares the backing. The provider is still produced from the library's whole subject.
    let backing_source =
        std::fs::read_to_string(readiness_fixture().join("backing/main.omg")).unwrap();
    let import_line = "use {images}/main.omg as backing;";
    let build_source = build_for("TestImage");
    assert!(build_source.contains(import_line));
    let relocated_source = build_source.replace(
        import_line,
        "use {images}/choices/observations.omg as backing;",
    );
    let vendor_modules = [
        ("main.omg", ""),
        ("choices/observations.omg", backing_source.as_str()),
    ];
    check_with_vendor(&relocated_source, &vendor_modules).unwrap();
    // The same library still answers through the provider the Build named.
    let alternate_source =
        relocated_source.replace("|backing|::TestImage", "|backing|::OtherImage");
    assert_refused_with(
        check_with_vendor(&alternate_source, &vendor_modules),
        WRONG_BACKING,
    );
}

#[test]
fn a_backing_that_is_private_or_absent_is_refused() {
    for backing_name in ["PrivateImage", "MissingImage"] {
        assert_refused_with(
            check(&build_for(backing_name)),
            "no visible public implementation in its supplied library",
        );
    }
}

#[test]
fn the_installed_provider_survives_a_product_dependency_wait() {
    let read_line = "    let observed: address = |image|::ProgramImage::retained_suffix_start();";
    let wait_statements = "    let request: DependencyDescription = |dependency|::from_source(Source::Path { location: \"product\" });\n\
    let registration: DependencyRegistration = Build::dependency(builder, request);\n\
    suspends? Build::prepare_dependency(builder, registration);";
    for read_first in [false, true] {
        let (prior, guard) = if read_first {
            (
                "    let prior: address = |image|::ProgramImage::retained_suffix_start();\n",
                "prior == observed && observed == expected",
            )
        } else {
            ("", "observed == expected")
        };
        let render_source = |backing_name| {
            let build_source = build_for(backing_name);
            assert!(build_source.contains(read_line) && build_source.contains("observed == 64"));
            let updated = build_source
                .replace(
                    read_line,
                    &format!(
                        "{prior}{wait_statements}\n{read_line}\n    let expected: address = expected_offset();"
                    ),
                )
                .replace("observed == 64", guard);
            format!(
                "use {{omega}}/build/dependency.omg;\n{updated}\nmachine expected_offset() -> address {{ 64 }}\n"
            )
        };
        check(&render_source("TestImage")).unwrap();
        assert_refused_with(check(&render_source("OtherImage")), WRONG_BACKING);
    }
}

#[test]
fn an_untaken_arm_still_requires_its_supplied_backing() {
    let build_source = "use main.omg as app;\n\
use {omega}/language/core/process/program_image.omg as image;\n\
use {images}/main.omg as backing;\n\
machine build(builder: @mutable BuildPlan) suspends? {\n\
    builder.product = BuildProduct::Application { name: \"untaken_readiness\" };\n\
    transition false { true -> suspends? unused(builder), false -> finish(builder) }\n\
    machine unused(builder: @mutable BuildPlan) suspends? {\n\
        suspends? Build::await_provider::<|image|::ProgramImage, |backing|::TestImage>(builder);\n\
    }\n\
    machine finish(builder: @mutable BuildPlan) { Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main); }\n\
}\n";
    check(build_source).unwrap();
    assert_refused_with(
        check(&build_source.replace("|backing|::TestImage", "|backing|::MissingImage")),
        "no visible public implementation in its supplied library",
    );
}

#[test]
fn a_newly_installed_wait_runs_on_the_receivers_disjoint_private_cell() {
    let supplier_source = include_str!(
        "../../../../../../tests/fixtures/synchronization/run/independent_wait/supplier/main.omg"
    );
    let build_source = "use main.omg as app;\n\
use {images}/main.omg as signals;\n\
machine build(builder: @mutable BuildPlan) suspends? terminates? {\n\
    builder.product = BuildProduct::Application { name: \"deferred_wait\" };\n\
    mutable signal: |signals|::Signal;\n\
    signal.word.store(0, Publish);\n\
    suspends? Build::await_provider::<|signals|::Wait, |signals|::ObservedWait>(builder);\n\
    |signals|::Wait::until_clear(@signal);\n\
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);\n\
}";
    check_with_vendor(build_source, &[("main.omg", supplier_source)]).unwrap();
}
