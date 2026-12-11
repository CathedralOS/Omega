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

#[test]
fn cpu_feature_obligations_cover_packed_instructions_and_calls() {
    let source = include_str!("../../fixtures/cpu_features/positive/guarded_simd/main.omg");
    let build = include_str!("../../fixtures/cpu_features/positive/guarded_simd/build.omg");
    let query = "|x86|::cpu_supports(|x86|::Feature::Avx2)";
    let unguarded = source.replace(&format!("requires {query}"), "");
    let unrelated = source.replace(&format!("transition {query}"), "transition true");
    let implied = source.replace(
        &format!("transition {query}"),
        "transition |x86|::cpu_supports(|x86|::Feature::Avx512f)",
    );
    let trap = source
        .replace(&format!("requires {query}"), "crashes? Trap")
        .replace(
            ") -> [i32; 8] {\n    transition",
            ") -> [i32; 8] crashes? Trap {\n    transition",
        )
        .replace("machine main() {", "machine main() crashes? Trap {");
    let direct = unguarded.replace("dispatch(@values, @values)", "add(@values, @values)");
    let direct_trap = trap.replace("dispatch(@values, @values)", "add(@values, @values)");
    let guarded_trap = source.replace(
        &format!("requires {query}"),
        &format!("crashes? Trap !{query}"),
    );
    let wrong_trap = source.replace(
        &format!("requires {query}"),
        "crashes? Trap !|x86|::cpu_supports(|x86|::Feature::Fma)",
    );
    for (name, program, policy, accepted) in [
        ("runtime", source, "Runtime", true),
        ("guaranteed", &unguarded, "Guaranteed", true),
        ("implied", &implied, "Runtime", true),
        ("trap", &trap, "Runtime", true),
        ("guarded_trap", &guarded_trap, "Runtime", true),
        ("wrong_trap", &wrong_trap, "Runtime", false),
        ("unguarded", &unguarded, "Runtime", false),
        ("unrelated", &unrelated, "Runtime", false),
        ("disabled", &direct, "Disabled", false),
        ("disabled_trap", &direct_trap, "Disabled", false),
        ("disabled_guarded", source, "Disabled", true),
    ] {
        let settings = build.replace(
            "CpuFeaturePolicy::Runtime",
            &format!("CpuFeaturePolicy::{policy}"),
        );
        let (compiled, report) = project::check(
            name,
            &[("main.omg", program), ("build.omg", &settings)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(compiled, accepted, "{name}: {report}");
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn cpu_feature_dispatch_executes_the_expected_vector_or_fallback() {
    let source = include_str!("../../fixtures/cpu_features/positive/guarded_simd/main.omg");
    let build = include_str!("../../fixtures/cpu_features/positive/guarded_simd/build.omg");
    let scratch = project::stage(
        "cpu-feature-dispatch",
        &[("main.omg", source), ("build.omg", build)],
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
    assert!(output.status.success(), "{report}");
    assert!(
        report.lines().any(|line| {
            line.contains("test `dispatch_result`")
                && line.contains("passed on Psi interpreter, native")
                && line.contains("native/Psi comparison agrees")
        }),
        "{report}"
    );
}

#[test]
fn hosted_aarch64_cpu_queries_link_the_target_os_probe() {
    let source = include_str!("../../fixtures/cpu_features/positive/hosted_arm/main.omg");
    let build = include_str!("../../fixtures/cpu_features/positive/hosted_arm/build.omg");
    for (target, symbol) in [
        ("linux_arm64", "getauxval"),
        ("macos_arm64", "_sysctlbyname"),
        ("windows_arm64", "IsProcessorFeaturePresent"),
    ] {
        let scratch = project::stage(
            "arm-cpu-query",
            &[("main.omg", source), ("build.omg", build)],
        );
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--target",
                target,
                "--build-dir",
                "out",
                "build.omg",
            ],
        );
        assert!(
            output.status.success(),
            "{target}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let name = if target == "windows_arm64" {
            "omega-program.exe"
        } else {
            "omega-program"
        };
        let image = std::fs::read(scratch.path().join("out").join(name)).unwrap();
        assert!(
            image
                .windows(symbol.len())
                .any(|window| window == symbol.as_bytes()),
            "{target} lacks {symbol}"
        );
    }
}
