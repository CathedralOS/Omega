use super::project;

const MAIN: &str = include_str!("../../fixtures/cpu_features/positive/mixed_policies/main.omg");
const BUILD: &str = include_str!("../../fixtures/cpu_features/positive/mixed_policies/build.omg");

fn check(name: &str, build: &str) -> (bool, String) {
    project::check(
        name,
        &[("main.omg", MAIN), ("build.omg", build)],
        &["--check", "--target", "linux_x86_64", "build.omg"],
    )
}

#[test]
fn cpu_feature_policies_are_typed_and_evaluated_per_target_row() {
    let (compiled, stderr) = check("cpu-feature-policies", BUILD);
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

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn folded_cpu_queries_agree_between_psi_and_native() {
    let scratch = project::stage(
        "folded-cpu-queries",
        &[("build.omg", BUILD), ("main.omg", MAIN)],
    );
    let arguments = ["--target", "linux_x86_64", "build.omg"];
    let psi = project::omega(scratch.path(), &[&["run"][..], &arguments].concat());
    let native = project::build_and_run(scratch.path(), &arguments);

    assert!(psi.status.success(), "{psi:?}");
    assert!(native.status.success(), "{native:?}");
    assert!(psi.stdout.is_empty(), "{psi:?}");
    assert!(native.stdout.is_empty(), "{native:?}");
}
