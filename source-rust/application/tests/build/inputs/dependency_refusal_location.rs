// End-to-end CLI check that checker refusals inside a dependency package report both the machine name and its source position in the dependency file.

use super::project;

// Exercise all five cast obligations. Only the last predicate fails, so the
// diagnostic must locate that addition in the dependency, not the caller.
#[test]
fn a_refusal_inside_a_dependency_names_its_machine_and_file_position() {
    let check = |expression: &str| {
        let dependency = format!(
            "// Only the fifth predicate requires a value above one.

public machine value() -> i32 {{
{expression}
}}
domain i32::D1 requires self >= 0i32;
domain i32::D2 requires self >= 0i32;
domain i32::D3 requires self >= 0i32;
domain i32::D4 requires self >= 0i32;
domain i32::D5 requires self >= 2i32;
"
        );
        project::check(
        "dependency-refusal-location",
        &[
            (
                "main.omg",
                "use {kit}/main.omg as kit;\n\nmachine main() {\n    let result_value: i32 = |kit|::value();\n}\n",
            ),
            (
                "build.omg",
                "use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"consumer\" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    mutable description: DependencyDescription = |dependency|::from_source(Source::Path { location: \"dep\" });
    |dependency|::with_alias(@mutable description, \"kit\");
    let registered: DependencyRegistration = Build::dependency(builder, description);
}
",
            ),
            ("dep/main.omg", &dependency),
            (
                "dep/build.omg",
                "machine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Package { name: \"kernel\" };\n}\n",
            ),
        ],
        &["--check", "--target", "linux_x86_64", "main.omg"],
    )
    };
    let additions = "1i32 as + D1 + D2 + D3 + D4 + D5";
    let (success, stderr) = check(&format!("    {additions}"));
    assert!(!success, "{stderr}");
    assert!(
        stderr.contains("machine's result declares no domain"),
        "{stderr}"
    );

    // Explicit erasure lets the checker reach all five additions. Keep D5 at column 33.
    let (success, stderr) = check(&format!("   ({additions}) as -D1 -D2 -D3 -D4 -D5"));
    assert!(!success, "{stderr}");
    let refusal = stderr
        .lines()
        .position(|line| {
            line.contains("cannot prove the value of this cast is in the domain it adds")
                && line.contains("domain `i32::D5` requires `self >= 2`")
        })
        .unwrap_or_else(|| panic!("the checker refuses the dependency's machine: {stderr}"));
    let lines: Vec<&str> = stderr.lines().collect();
    assert!(
        lines[refusal].contains("in machine `value`"),
        "the refusal names its machine: {stderr}"
    );
    let location = lines
        .get(refusal + 1)
        .map(|line| line.trim())
        .unwrap_or_default();
    // The path is the captured package root, which may be the temporary
    // directory's canonical spelling; compare its tail.
    let path = location
        .strip_prefix("in package `kernel`, ")
        .and_then(|rest| rest.strip_suffix(":4:33"))
        .unwrap_or_else(|| panic!("the refusal is placed at kernel's 4:33: {stderr}"));
    assert!(
        std::path::Path::new(path).ends_with(std::path::Path::new("dep").join("main.omg")),
        "the refusal is placed in the dependency's file: {stderr}"
    );
}
