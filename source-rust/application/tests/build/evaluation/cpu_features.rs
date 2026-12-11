use super::project;

const MAIN: &str = include_str!("../../fixtures/cpu_features/positive/mixed_policies/main.omg");

fn check(name: &str, build: &str) -> (bool, String) {
    project::check(
        name,
        &[("main.omg", MAIN), ("build.omg", build)],
        &["--check", "--target", "linux_x86_64", "build.omg"],
    )
}

#[test]
fn cpu_feature_policies_are_typed_and_evaluated_per_target_row() {
    let (compiled, stderr) = check(
        "cpu-feature-policies",
        include_str!("../../fixtures/cpu_features/positive/mixed_policies/build.omg"),
    );
    assert!(compiled, "{stderr}");
}

#[test]
fn cpu_feature_policies_refuse_a_feature_from_the_wrong_isa_even_on_an_inactive_row() {
    let (compiled, stderr) = check(
        "foreign-cpu-feature",
        include_str!("../../fixtures/cpu_features/negative/foreign_architecture/build.omg"),
    );
    assert!(!compiled, "{stderr}");
    assert!(
        stderr.contains("requires `CpuFeatureSetting` with `Extension = |aarch64_features|::Feature`, but this value carries `|x86_features|::Feature`"),
        "{stderr}"
    );
}
