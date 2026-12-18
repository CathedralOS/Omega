// Integration tests verifying that the build evaluator discharges true evaluator-level `requires` clauses (such as 64-bit `address::Bound`) and refuses false or argument-dependent preconditions before entry.

use super::project;

fn check(name: &str, clause: &str) -> (bool, String) {
    let build = format!(
        "use main.omg as app;
machine build(builder: @mutable BuildPlan) requires {clause} {{
    builder.product = BuildProduct::Application {{ name: \"conditioned\" }};
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}}
"
    );
    project::check(
        name,
        &[("main.omg", "machine main() { }\n"), ("build.omg", &build)],
        &["--check", "--target", "linux_x86_64", "main.omg"],
    )
}

#[test]
fn a_build_entry_may_require_the_evaluators_address_width() {
    let (compiled, stderr) = check("width", "address::Bound == 18446744073709551616");
    assert!(compiled, "{stderr}");
}

#[test]
fn a_build_entry_requirement_false_of_the_evaluator_stops_the_build() {
    for (name, clause) in [
        ("narrow", "address::Bound == 4294967296"),
        ("false", "1u64 == 2u64"),
    ] {
        let (compiled, stderr) = check(name, clause);
        assert!(!compiled, "{clause}");
        assert!(
            stderr.contains("the build entry's `requires` does not hold for this build evaluator"),
            "{stderr}"
        );
    }
}

#[test]
fn a_build_entry_requirement_over_the_build_is_refused_by_name() {
    let (compiled, stderr) = check("argument", "builder.tests.disabled == false");
    assert!(!compiled);
    assert!(
        stderr.contains("a build entry `requires` clause over its arguments"),
        "{stderr}"
    );
}
