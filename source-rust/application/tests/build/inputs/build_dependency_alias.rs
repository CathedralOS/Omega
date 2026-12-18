// End-to-end CLI check that a Build aliasing a path dependency through multiple byte-view regions compiles cleanly.

use super::project;

// `from_source` stores a byte view in `Source::Path.location` and `with_alias`
// stores a second byte view in the same description. The checker used to look
// up byte-view field types by shape, which became ambiguous once two view
// declarations shared a shape and rejected `Source::Path.location` as an
// internal checker defect.
#[test]
fn a_build_that_aliases_a_path_dependency_compiles() {
    let Some(host) = target::TargetProfile::host_if_supported() else {
        return;
    };
    let build = format!(
        r#"use main.omg as app;
use {{omega}}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "consumer" }};
    mutable description: DependencyDescription = |dependency|::from_source(Source::Path {{ location: "dep" }});
    |dependency|::with_alias(@mutable description, "kit");
    _ = Build::dependency(builder, description);
    Build::bind(builder, {}::ProgramEntry, |app|::main);
}}
"#,
        host.target_name()
    );
    let (compiled, stderr) = project::check(
        "build-dependency-alias",
        &[
            (
                "main.omg",
                "use {kit}/main.omg as answers;\n\nmachine main() {\n    _ = |answers|::value();\n}\n",
            ),
            ("build.omg", &build),
            (
                "dep/main.omg",
                "public machine value() -> i32 {\n    7\n}\n",
            ),
            (
                "dep/build.omg",
                "machine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Package { name: \"kernel\" };\n}\n",
            ),
        ],
        &["--check", "main.omg"],
    );
    assert!(compiled, "{stderr}");
}
