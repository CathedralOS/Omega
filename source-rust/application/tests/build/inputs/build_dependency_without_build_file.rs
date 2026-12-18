// End-to-end CLI check that a dependency directory lacking `build.omg` is refused for having no declared named owner rather than an internal parser error.

use super::project;

fn check(name: &str, dependency_build: Option<&str>) -> (bool, String) {
    let mut files = vec![
        ("main.omg", "machine entry() -> i32 {\n    0\n}\n"),
        (
            "build.omg",
            "use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: \"consumer\" };
    mutable description: DependencyDescription = |dependency|::from_source(Source::Path { location: \"dep\" });
    |dependency|::with_alias(@mutable description, \"dep\");
    let registered: DependencyRegistration = Build::dependency(builder, description);
}
",
        ),
        ("dep/main.omg", "public machine value() -> i32 {\n    7\n}\n"),
    ];
    if let Some(build) = dependency_build {
        files.push(("dep/build.omg", build));
    }
    project::check(name, &files, &["--check", "main.omg"])
}

#[test]
fn a_dependency_with_a_build_file_compiles() {
    let (compiled, stderr) = check(
        "declared",
        Some(
            "machine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Package { name: \"kernel\" };\n}\n",
        ),
    );
    assert!(compiled, "{stderr}");
}

// A dependency without `build.omg` receives the compiler's default Build after
// the root sources are already admitted. We used to leave the parser's primary
// coordinate on the root source, tripping an internal "consumer cohort" error
// instead of refusing the dependency for having no declared package name.
#[test]
fn a_dependency_without_a_build_file_is_refused_for_having_no_named_owner() {
    let (compiled, stderr) = check("undeclared", None);
    assert!(!compiled);
    assert!(
        stderr.contains("default Build has no declared named source owner"),
        "{stderr}"
    );
    assert!(!stderr.contains("consumer cohort"), "{stderr}");
}
