// Integration tests verifying that a Build can pass toolchain-settled target constants (`linux_x86_64`, `windows_x86_64`) to helpers without leaving unevaluated constants for Product typing.

use super::project;

fn check(name: &str, build_body: &str) -> (bool, String) {
    let build = format!(
        "use main.omg as app;
machine observe(target: BuildTarget) {{ }}
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: \"settled\" }};
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
{build_body}}}
"
    );
    project::check(
        name,
        &[("main.omg", "machine main() { }\n"), ("build.omg", &build)],
        &["--check", "--target", "linux_x86_64", "main.omg"],
    )
}

#[test]
fn a_build_that_names_no_constant_compiles() {
    let (compiled, stderr) = check("control", "");
    assert!(compiled, "{stderr}");
}

#[test]
fn a_build_that_reads_a_target_constant_compiles() {
    let (compiled, stderr) = check(
        "target-constant",
        "    observe(linux_x86_64);\n    observe(windows_x86_64);\n",
    );
    assert!(compiled, "{stderr}");
}
