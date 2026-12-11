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
    for (source, should_pass) in [
        (MAIN.to_owned(), true),
        (
            MAIN.replace("false -> done()", "false -> unexpected()"),
            false,
        ),
    ] {
        let scratch = project::stage(
            "folded-cpu-queries",
            &[("build.omg", BUILD), ("main.omg", &source)],
        );
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--compare-tests",
                "--target",
                "linux_x86_64",
                "build.omg",
            ],
        );
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        assert_eq!(output.status.success(), should_pass, "{report}");
        let guaranteed = report
            .lines()
            .find(|line| line.contains("test `guaranteed_feature`"))
            .unwrap_or_else(|| panic!("{report}"));
        assert!(
            guaranteed.contains("passed on Psi interpreter, native"),
            "{report}"
        );
        assert!(
            guaranteed.contains("native/Psi comparison agrees"),
            "{report}"
        );
        let disabled = report
            .lines()
            .find(|line| line.contains("test `disabled_feature`"))
            .unwrap_or_else(|| panic!("{report}"));
        let expected = if should_pass {
            "passed on Psi interpreter, native"
        } else {
            "crashed with Trap"
        };
        assert!(disabled.contains(expected), "{report}");
        assert!(
            disabled.contains("native/Psi comparison agrees"),
            "{report}"
        );
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn runtime_cpu_queries_agree_with_the_host_on_psi_and_native() {
    let build = BUILD.replace("CpuFeaturePolicy::Guaranteed", "CpuFeaturePolicy::Runtime");
    let source = MAIN.replace("Feature::Avx)", "Feature::Avx2)");
    let scratch = project::stage(
        "runtime-cpu-queries",
        &[("build.omg", &build), ("main.omg", &source)],
    );
    let output = project::omega(
        scratch.path(),
        &[
            "build",
            "--compare-tests",
            "--target",
            "linux_x86_64",
            "build.omg",
        ],
    );
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let available = std::arch::is_x86_feature_detected!("avx2");
    assert_eq!(output.status.success(), available, "{report}");
    let result = report
        .lines()
        .find(|line| line.contains("test `guaranteed_feature`"))
        .unwrap_or_else(|| panic!("{report}"));
    assert!(result.contains("native/Psi comparison agrees"), "{report}");
    assert!(
        result.contains(if available {
            "passed on Psi interpreter, native"
        } else {
            "crashed with Trap"
        }),
        "{report}"
    );
}
