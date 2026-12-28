// End-to-end checks that Build and Product imports stay scoped to their own stage and only resolve files needed by the active stage.

use super::project;

/// The Build has a local helper and registers `dep/` for the Product.
fn check(name: &str, imports: &str, body: &str, product: &str) -> (bool, String) {
    let build = format!(
        "{imports}use main.omg as app;
use {{omega}}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: \"deferred\" }};
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    mutable lib_request: DependencyDescription = |dependency|::from_source(Source::Path {{ location: \"dep\" }});
    |dependency|::with_alias(@mutable lib_request, \"lib\");
    let lib_registered: DependencyRegistration = Build::dependency(builder, lib_request);
{body}}}
"
    );
    project::check(
        name,
        &[
            ("main.omg", product),
            ("helper.omg", "public machine value() -> i32 { 7 }"),
            ("build.omg", &build),
            (
                "dep/build.omg",
                "machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: \"kit_package\" };
}
",
            ),
            ("dep/main.omg", "public machine v() -> i32 { 7 }\n"),
        ],
        &["--check", "--target", "linux_x86_64", "build.omg"],
    )
}

const PRODUCT: &str = r#"use {lib}/main.omg as values;
machine main() {
    let seven: i32 = |values|::v();
}
"#;

#[test]
fn a_build_calls_its_local_helper_and_the_product_calls_its_own_dependency() {
    let (compiled, stderr) = check(
        "separate-libraries",
        "use helper.omg as helper;\n",
        "    let seven: i32 = |helper|::value();\n",
        PRODUCT,
    );
    assert!(compiled, "{stderr}");
}

#[test]
fn an_unused_external_build_import_warns_without_a_supplied_library() {
    let (compiled, stderr) = check(
        "missing-build-library",
        "use {kit}/main.omg as kit;\n",
        "",
        PRODUCT,
    );
    assert!(compiled, "{stderr}");
    assert_eq!(
        stderr.matches("unused file import `kit`").count(),
        1,
        "{stderr}"
    );
}

#[test]
fn the_product_must_resolve_its_own_files() {
    let (compiled, stderr) = check(
        "product-unknown",
        "",
        "",
        "\nuse missing.omg as missing;\nmachine main() { |missing|::run(); }",
    );
    assert!(
        !compiled
            && stderr.contains("no admitted logical file `missing.omg`")
            && stderr.contains("main.omg:2:5"),
        "{stderr}"
    );
}

#[test]
fn a_product_registration_cannot_supply_an_import_to_its_build() {
    let (compiled, stderr) = check(
        "wrong-scope",
        "use {lib}/main.omg as values;\n",
        "    _ = |values|::v();\n",
        PRODUCT,
    );
    assert!(
        !compiled
            && stderr.contains("Build import `{lib}/main.omg as values` has no supplied source")
            && stderr.contains("build.omg:1:5"),
        "{stderr}"
    );
}

#[test]
fn a_shared_file_resolves_only_the_imports_needed_by_the_selected_stage() {
    let shared = r#"use future.omg as future;
public machine prepare() -> bool8 { true }
public machine read_future() -> i32 { |future|::value() }
"#;
    let positive_build = r#"use main.omg as app;
use shared.omg as shared;
machine build(builder: @mutable BuildPlan) {
    let ready: bool8 = |shared|::prepare();
    builder.product = BuildProduct::Application { name: "shared_stage" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
    let negative_build = r#"use main.omg as app;
use shared.omg as shared;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "shared_stage" };
    transition false {
        true -> call_future(),
        false -> done(builder)
    }
    machine call_future() {
        _ = |shared|::read_future();
    }
    machine done(builder: @mutable BuildPlan) {
        Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    }
}
"#;
    let (compiled, stderr) = project::check(
        "shared-stage-positive",
        &[
            ("main.omg", "machine main() {}\n"),
            ("shared.omg", shared),
            ("build.omg", positive_build),
        ],
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
    assert!(compiled, "{stderr}");

    let (compiled, stderr) = project::check(
        "shared-stage-negative",
        &[
            ("main.omg", "machine main() {}\n"),
            ("shared.omg", shared),
            ("build.omg", negative_build),
        ],
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
    assert!(
        !compiled
            && stderr.contains("no admitted logical file `future.omg`")
            && stderr.contains("shared.omg:1:5"),
        "{stderr}"
    );
}

#[test]
fn staged_handoff_replaces_retired_build_dependency_and_post_prepare_imports() {
    let dependency_build = r#"machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "helper_pkg" };
}
"#;
    let dependency_main = "public machine value() -> i32 { 7 }\n";

    // Positive twin: a preparing Build registers the dependency and hands off
    // to a successor stage whose imports are fixed before entry.
    let preparing_build = r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "../dep" });
    |dependency|::with_alias(@mutable request, "helper");
    _ = Build::dependency(builder, request);
    builder.product = BuildProduct::InterpretedBuild { entry: "stage.omg" };
}
"#;
    let successor_stage = r#"use main.omg as app;
use {helper}/main.omg as helper;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "staged_handoff" };
    let seven: i32 = |helper|::value();
    transition seven == 7 {
        true -> finish(builder),
        _ -> wrong(builder)
    }
    machine finish(builder: @mutable BuildPlan) {
        Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    }
    machine wrong(builder: @mutable BuildPlan) {
        builder.product = BuildProduct::Unselected;
    }
}
"#;
    let scratch = project::stage(
        "staged-handoff-positive",
        &[
            ("dep/build.omg", dependency_build),
            ("dep/main.omg", dependency_main),
            ("app/main.omg", "machine main() {}\n"),
            ("app/build.omg", preparing_build),
            ("app/stage.omg", successor_stage),
        ],
    );
    let (command_succeeded, report) = project::status(&project::omega(
        &scratch.path().join("app"),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    ));
    assert!(command_succeeded, "{report}");

    // Negative twin 1: self-registration through retired `Build::build_dependency` is refused.
    let retired_build_dependency = r#"use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    let request: DependencyDescription = |dependency|::from_source(Source::Path { location: "../dep" });
    _ = Build::build_dependency(builder, request);
    builder.product = BuildProduct::Package { name: "retired" };
}
"#;
    std::fs::write(
        scratch.path().join("app/build.omg"),
        retired_build_dependency,
    )
    .unwrap();
    let (command_succeeded, report) = project::status(&project::omega(
        &scratch.path().join("app"),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    ));
    assert!(
        !command_succeeded
            && report.contains("no visible declaration")
            && report.contains("build.omg:4:9"),
        "{report}"
    );

    // Negative twin 2: waiting on `Build::prepare_dependency` does not compile
    // a successor program with the newly prepared dependency's imports.
    let post_prepare_import = r#"use main.omg as app;
use {helper}/main.omg as helper;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) suspends? {
    builder.product = BuildProduct::Application { name: "post_prepare" };
    mutable request: DependencyDescription = |dependency|::from_source(Source::Path { location: "../dep" });
    |dependency|::with_alias(@mutable request, "helper");
    let registered: DependencyRegistration = Build::dependency(builder, request);
    suspends? Build::prepare_dependency(builder, registered);
    _ = |helper|::value();
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
    std::fs::write(scratch.path().join("app/build.omg"), post_prepare_import).unwrap();
    let (command_succeeded, report) = project::status(&project::omega(
        &scratch.path().join("app"),
        &["--check", "--target", "linux_x86_64", "build.omg"],
    ));
    assert!(
        !command_succeeded
            && report.contains("Build import `{helper}/main.omg as helper` has no supplied source")
            && report.contains("build.omg:2:5"),
        "{report}"
    );
}
