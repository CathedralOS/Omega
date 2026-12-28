// Integration tests for per-target CPU feature policies (`Guaranteed`, `Runtime`, `Disabled`), guarded SIMD/assembly obligations, OS probe linking, native/Psi query agreement, and AArch64 auto-vectorization.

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

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn arm_feature_guard_proves_only_its_true_edge_and_runs_on_the_host_stack() {
    let build = include_str!("../../fixtures/cpu_features/positive/hosted_arm/build.omg");
    let source = r#"use {omega}/language/core/hardware/aarch64.omg as chip;
machine guarded() requires |chip|::cpu_supports(|chip|::Feature::DotProd) {}
machine main() {
    match |chip|::cpu_supports(|chip|::Feature::DotProd) {
        true -> guarded(),
        false -> done()
    };
    machine done() {}
}"#;
    let project = project::stage(
        "hosted-feature-guard",
        &[("main.omg", source), ("build.omg", build)],
    );
    let psi = project::omega(project.path(), &["run", "main.omg"]);
    assert!(psi.status.success(), "{psi:?}");
    let native = project::build_and_run(project.path(), &["--offline", "build.omg"]);
    assert!(native.status.success(), "{native:?}");

    for marker in ["suspends", "blocks", "suspends?", "blocks?"] {
        let marked = format!(
            r#"use {{omega}}/language/core/hardware/aarch64.omg as chip;
machine main() {{ let observed: bool8 = {marker} |chip|::cpu_supports(|chip|::Feature::DotProd); }}"#
        );
        let (command_succeeded, report) = project::check(
            "feature-waiting",
            &[("build.omg", build), ("main.omg", &marked)],
            &["--check", "build.omg"],
        );
        assert_eq!(
            command_succeeded,
            marker.ends_with('?'),
            "{marker}: {report}"
        );
        if !command_succeeded {
            assert!(
                report.contains("CPU feature queries never suspend or block"),
                "{report}"
            );
        }
    }

    let reversed = source
        .replace("true -> guarded()", "true -> done()")
        .replace("false -> done()", "false -> guarded()");
    let imitation = source.replace("{omega}/language/core/hardware/aarch64.omg", "other.omg");
    for invalid in [reversed, imitation] {
        let (command_succeeded, report) = project::check(
            "unproved-feature",
            &[
                ("build.omg", build),
                ("main.omg", &invalid),
                (
                    "other.omg",
                    "public data Feature [copy] { case DotProd; }
public machine cpu_supports(feature: Feature) -> bool8 { false }",
                ),
            ],
            &["--check", "build.omg"],
        );
        assert!(
            !command_succeeded && report.contains("cannot prove requires contract"),
            "{report}"
        );
    }
}

fn arm_build(settings: &[(&str, &str)]) -> String {
    let mut build = String::from(
        r#"use {omega}/language/core/hardware/aarch64.omg as chip;
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "feature_policy" };
"#,
    );
    for (index, (feature, policy)) in settings.iter().enumerate() {
        build.push_str(&format!(
            "builder.cpu_features.macos_arm64[{index}] = CpuFeatureSetting::<|chip|::Feature>::Set {{
                feature: |chip|::Feature::{feature}, policy: CpuFeaturePolicy::{policy}
            }};\n"
        ));
    }
    build.push_str("Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);\n}");
    build
}

#[test]
fn selected_arm_policy_controls_calls_and_executable_guards() {
    let source = r#"use {omega}/language/core/hardware/aarch64.omg as chip;
machine guarded() crashes? Trap !|chip|::cpu_supports(|chip|::Feature::DotProd) {}
machine main() { guarded(); }"#;
    let probe = "|chip|::cpu_supports(|chip|::Feature::DotProd)";
    let present = source.replace(&format!("!{probe}"), probe);
    let dispatch = source.replace(
        "guarded();",
        &format!(
            "match {probe} {{ true -> done(), false -> bad() }};
        machine done() {{}}
        machine bad() crashes Trap {{ crash Trap; }}"
        ),
    );
    for (policy, program, expected) in [
        ("Guaranteed", source, true),
        ("Guaranteed", present.as_str(), false),
        ("Disabled", source, false),
        ("Disabled", present.as_str(), true),
        ("Runtime", source, false),
        ("Runtime", present.as_str(), false),
        ("Guaranteed", dispatch.as_str(), true),
        ("Disabled", dispatch.as_str(), false),
        ("Runtime", dispatch.as_str(), false),
    ] {
        // The other bound product uses its own policy and must not affect this selection.
        let build = arm_build(&[("DotProd", policy)]).replace(
            "Build::bind(",
            "Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);\nBuild::bind(",
        );
        let (accepted, report) = project::check(
            "selected-feature-policy",
            &[("build.omg", &build), ("main.omg", program)],
            &[
                "--emit-psi",
                "checked.psi",
                "--target",
                "macos_arm64",
                "build.omg",
            ],
        );
        assert_eq!(accepted, expected, "{policy} {program}: {report}");
        if !accepted {
            assert!(report.contains("uncovered Trap"), "{report}");
        }
    }
}

#[test]
fn portable_simd_wrapper_uses_only_the_selected_isa() {
    let source = r#"use {hardware}/simd/u32x4.omg as lanes;
use {hardware}/simd/simd.omg as simd;
machine main() {
    let value: |simd|::Lanes<u32, 4> = |lanes|::min(@|lanes|::splat(3u32), @|lanes|::splat(5u32));
}"#;
    let build = format!(
        "use {{omega}}/build/dependency.omg;\n{}",
        arm_build(&[]).replace("Build::bind(", r#"_ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    Build::bind("#),
    );
    let (accepted, report) = project::check(
        "arm-simd-minimum",
        &[("build.omg", &build), ("main.omg", source)],
        &[
            "--emit-psi",
            "checked.psi",
            "--target",
            "macos_arm64",
            "build.omg",
        ],
    );
    assert!(accepted, "{report}");
}

#[test]
fn runtime_baseline_does_not_prove_its_own_packed_obligation() {
    let source = r#"asm machine add(destination: @write [i16; 8], left: @[i16; 8], right: @[i16; 8]) {
    vpaddw $destination, left, right;
    ret;
}
machine main() {
    let values: [i16; 8] = [1i16, 2i16, 3i16, 4i16, 5i16, 6i16, 7i16, 8i16];
    mutable output: [i16; 8];
    add(@write output, @values, @values);
}"#;
    for (policy, accepted) in [
        ("Guaranteed", true),
        ("Runtime", false),
        ("Disabled", false),
    ] {
        let plan = arm_build(&[
            ("DotProd", "Runtime"),
            ("Pmull", "Runtime"),
            ("Sha3", "Runtime"),
            ("Neon", policy),
        ]);
        let (command_succeeded, report) = project::check(
            "arm-baseline-override",
            &[("build.omg", &plan), ("main.omg", source)],
            &["--check", "--target", "macos_arm64", "build.omg"],
        );
        assert_eq!(command_succeeded, accepted, "{policy}: {report}");
        if policy == "Runtime" {
            assert!(report.contains("uncovered Trap"), "{report}");
        } else if policy == "Disabled" {
            assert!(report.contains("disabled CPU feature"), "{report}");
        }
    }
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
    let unrelated = source.replace(&format!("match {query}"), "match true");
    let implied = source.replace(
        &format!("match {query}"),
        "match |x86|::cpu_supports(|x86|::Feature::Avx512f)",
    );
    let trap = source
        .replace(&format!("requires {query}"), "crashes? Trap")
        .replace(
            ") -> [i32; 8] {\n    let outcome",
            ") -> [i32; 8] crashes? Trap {\n    let outcome",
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
            "feature_policy.exe"
        } else {
            "feature_policy"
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

#[test]
fn arch_x86_64_missing_feature_precondition_is_refused_at_compile_time() {
    let build = include_str!("../../fixtures/arch_x86_64/negative/missing_feature_guard/build.omg");
    let avx2_main =
        include_str!("../../fixtures/arch_x86_64/negative/missing_feature_guard/main.omg");
    let ssse3_main = r#"use {hardware}/x86_64/ssse3.omg as ssse3;
use {hardware}/x86_64/x86_64.omg as reg;

machine main() {
    let input: |reg|::M128i = |reg|::mm_set1_epi32(-5i32);
    _ = |ssse3|::mm_abs_epi32(@input);
}
"#;
    let pclmul_main = r#"use {hardware}/x86_64/pclmulqdq.omg as pclmul;
use {hardware}/x86_64/x86_64.omg as reg;

machine main() {
    let left: |reg|::M128i = |reg|::mm_setr_epi64x(3i64, 0i64);
    let right: |reg|::M128i = |reg|::mm_setr_epi64x(5i64, 0i64);
    _ = |pclmul|::mm_clmul_fold_si128(@left, @right);
}
"#;
    let avx512_main = r#"use {hardware}/x86_64/avx512.omg as avx512;
use {hardware}/x86_64/x86_64.omg as reg;

machine main() {
    let left: |reg|::M512 = |reg|::mm512_set1_ps(1.0f32);
    let right: |reg|::M512 = |reg|::mm512_set1_ps(2.0f32);
    _ = |avx512|::mm512_add_ps(@left, @right);
}
"#;
    for (case_name, source) in [
        ("arch-x86-64-missing-avx2", avx2_main),
        ("arch-x86-64-missing-ssse3", ssse3_main),
        ("arch-x86-64-missing-pclmulqdq", pclmul_main),
        ("arch-x86-64-missing-avx512f", avx512_main),
    ] {
        let (compiled, report) = project::check(
            case_name,
            &[("main.omg", source), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert!(
            !compiled,
            "{case_name} should be refused without CPU feature precondition: {report}"
        );
    }
}

#[test]
fn arch_x86_64_simd_dispatch_and_guaranteed_policy_check() {
    let dispatch_build =
        include_str!("../../fixtures/arch_x86_64/positive/simd_dispatch/build.omg");
    let dispatch_main = include_str!("../../fixtures/arch_x86_64/positive/simd_dispatch/main.omg");
    let guaranteed_build =
        include_str!("../../fixtures/arch_x86_64/positive/guaranteed_avx2/build.omg");
    let guaranteed_main =
        include_str!("../../fixtures/arch_x86_64/positive/guaranteed_avx2/main.omg");
    for target in ["linux_x86_64", "windows_x86_64"] {
        let (dispatch_ok, dispatch_report) = project::check(
            &format!("arch-x86-64-dispatch-{target}"),
            &[("main.omg", dispatch_main), ("build.omg", dispatch_build)],
            &["--check", "--target", target, "build.omg"],
        );
        assert!(dispatch_ok, "{target} dispatch failed: {dispatch_report}");

        let (guaranteed_ok, guaranteed_report) = project::check(
            &format!("arch-x86-64-guaranteed-{target}"),
            &[
                ("main.omg", guaranteed_main),
                ("build.omg", guaranteed_build),
            ],
            &["--check", "--target", target, "build.omg"],
        );
        assert!(
            guaranteed_ok,
            "{target} guaranteed failed: {guaranteed_report}"
        );
    }
}

#[cfg(all(
    any(target_os = "linux", target_os = "windows"),
    target_arch = "x86_64"
))]
#[test]
fn arch_x86_64_simd_wrappers_agree_between_psi_and_native() {
    let host_target = if cfg!(target_os = "windows") {
        "windows_x86_64"
    } else {
        "linux_x86_64"
    };

    let dispatch_scratch = project::stage(
        "arch-x86-64-simd-dispatch",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/arch_x86_64/positive/simd_dispatch/build.omg"),
            ),
            (
                "main.omg",
                include_str!("../../fixtures/arch_x86_64/positive/simd_dispatch/main.omg"),
            ),
        ],
    );
    let dispatch_output = project::omega(
        dispatch_scratch.path(),
        &[
            "build",
            "--compare-tests",
            "--target",
            host_target,
            "build.omg",
        ],
    );
    let dispatch_report = format!(
        "{}{}",
        String::from_utf8_lossy(&dispatch_output.stdout),
        String::from_utf8_lossy(&dispatch_output.stderr)
    );
    assert!(dispatch_output.status.success(), "{dispatch_report}");
    assert!(
        dispatch_report.lines().any(|line| {
            line.contains("test `layer1_x86_64_simd_dispatch`")
                && line.contains("passed on Psi interpreter, native")
                && line.contains("native/Psi comparison agrees")
        }),
        "{dispatch_report}"
    );

    if std::arch::is_x86_feature_detected!("avx2") && std::arch::is_x86_feature_detected!("fma") {
        let guaranteed_scratch = project::stage(
            "arch-x86-64-guaranteed-avx2",
            &[
                (
                    "build.omg",
                    include_str!("../../fixtures/arch_x86_64/positive/guaranteed_avx2/build.omg"),
                ),
                (
                    "main.omg",
                    include_str!("../../fixtures/arch_x86_64/positive/guaranteed_avx2/main.omg"),
                ),
            ],
        );
        let guaranteed_output = project::omega(
            guaranteed_scratch.path(),
            &[
                "build",
                "--compare-tests",
                "--target",
                host_target,
                "build.omg",
            ],
        );
        let guaranteed_report = format!(
            "{}{}",
            String::from_utf8_lossy(&guaranteed_output.stdout),
            String::from_utf8_lossy(&guaranteed_output.stderr)
        );
        assert!(guaranteed_output.status.success(), "{guaranteed_report}");
        assert!(
            guaranteed_report.lines().any(|line| {
                line.contains("test `guaranteed_avx2_and_fma`")
                    && line.contains("passed on Psi interpreter, native")
                    && line.contains("native/Psi comparison agrees")
            }),
            "{guaranteed_report}"
        );
    }
}

#[test]
fn arch_aarch64_missing_feature_precondition_is_refused_at_compile_time() {
    let build =
        include_str!("../../fixtures/arch_aarch64/negative/missing_feature_guard/build.omg");
    let dotprod_zero_main =
        include_str!("../../fixtures/arch_aarch64/negative/missing_feature_guard/main.omg");
    let dot_product_accumulation_source = r#"use {hardware}/aarch64/aarch64.omg as reg;
use {hardware}/aarch64/dotprod.omg;

machine main() {
    let accumulator: |reg|::Uint32x4 = |reg|::vdupq_n_u32(1u32);
    let left: |reg|::Uint8x16 = |reg|::vdupq_n_u8(2u8);
    let right: |reg|::Uint8x16 = |reg|::vdupq_n_u8(3u8);
    _ = |dotprod|::vdotq_u32(@accumulator, @left, @right);
}
"#;
    let dotprod_signed_main = r#"use {hardware}/aarch64/aarch64.omg as reg;
use {hardware}/aarch64/dotprod.omg;

machine main() {
    let accumulator: |reg|::Int32x4 = |reg|::vdupq_n_s32(1i32);
    let left: |reg|::Int8x16 = |reg|::vdupq_n_s8(-2i8);
    let right: |reg|::Int8x16 = |reg|::vdupq_n_s8(3i8);
    _ = |dotprod|::vdotq_s32(@accumulator, @left, @right);
}
"#;
    let pmull_main = r#"use {hardware}/aarch64/aarch64.omg as reg;
use {hardware}/aarch64/pmull.omg;

machine main() {
    let left: |reg|::Uint8x16 = |reg|::vdupq_n_u8(3u8);
    let right: |reg|::Uint8x16 = |reg|::vdupq_n_u8(5u8);
    _ = |pmull|::vmull_p64_fold(@left, @right);
}
"#;
    for target in ["linux_arm64", "windows_arm64"] {
        for (case_name, source) in [
            ("arch-aarch64-missing-dotprod-zero", dotprod_zero_main),
            (
                "arch-aarch64-missing-dotprod-u32",
                dot_product_accumulation_source,
            ),
            ("arch-aarch64-missing-dotprod-s32", dotprod_signed_main),
            ("arch-aarch64-missing-pmull", pmull_main),
        ] {
            let (compiled, report) = project::check(
                &format!("{case_name}-{target}"),
                &[("main.omg", source), ("build.omg", build)],
                &["--check", "--target", target, "build.omg"],
            );
            assert!(
                !compiled,
                "{case_name} on {target} should be refused without CPU feature precondition: {report}"
            );
        }
    }
}

#[test]
fn arch_aarch64_simd_dispatch_and_guaranteed_policy_check() {
    let dispatch_build =
        include_str!("../../fixtures/arch_aarch64/positive/simd_dispatch/build.omg");
    let dispatch_main = include_str!("../../fixtures/arch_aarch64/positive/simd_dispatch/main.omg");
    let guaranteed_build =
        include_str!("../../fixtures/arch_aarch64/positive/guaranteed_dotprod_pmull/build.omg");
    let guaranteed_main =
        include_str!("../../fixtures/arch_aarch64/positive/guaranteed_dotprod_pmull/main.omg");

    for target in ["linux_arm64", "macos_arm64", "windows_arm64"] {
        let dispatch_scratch = project::stage(
            &format!("arch-aarch64-dispatch-{target}"),
            &[("main.omg", dispatch_main), ("build.omg", dispatch_build)],
        );
        if target == "macos_arm64" {
            let dispatch_psi = project::omega(
                dispatch_scratch.path(),
                &["run", "--tests", "--target", target, "build.omg"],
            );
            let dispatch_psi_report = format!(
                "{}{}",
                String::from_utf8_lossy(&dispatch_psi.stdout),
                String::from_utf8_lossy(&dispatch_psi.stderr)
            );
            assert!(
                dispatch_psi.status.success(),
                "{target} dispatch Psi tests failed: {dispatch_psi_report}"
            );
        } else {
            let (dispatch_ok, dispatch_report) = project::check(
                &format!("arch-aarch64-dispatch-check-{target}"),
                &[("main.omg", dispatch_main), ("build.omg", dispatch_build)],
                &["--check", "--target", target, "build.omg"],
            );
            assert!(
                dispatch_ok,
                "{target} dispatch check failed: {dispatch_report}"
            );
        }

        let dispatch_build_output = project::omega(
            dispatch_scratch.path(),
            &[
                "build",
                "--target",
                target,
                "--build-dir",
                "out",
                "build.omg",
            ],
        );
        let dispatch_build_report = format!(
            "{}{}",
            String::from_utf8_lossy(&dispatch_build_output.stdout),
            String::from_utf8_lossy(&dispatch_build_output.stderr)
        );
        assert!(
            dispatch_build_output.status.success(),
            "{target} dispatch cross-build failed: {dispatch_build_report}"
        );

        let guaranteed_scratch = project::stage(
            &format!("arch-aarch64-guaranteed-{target}"),
            &[
                ("main.omg", guaranteed_main),
                ("build.omg", guaranteed_build),
            ],
        );
        let guaranteed_psi = project::omega(
            guaranteed_scratch.path(),
            &["run", "--tests", "--target", target, "build.omg"],
        );
        let guaranteed_psi_report = format!(
            "{}{}",
            String::from_utf8_lossy(&guaranteed_psi.stdout),
            String::from_utf8_lossy(&guaranteed_psi.stderr)
        );
        assert!(
            guaranteed_psi.status.success(),
            "{target} guaranteed Psi tests failed: {guaranteed_psi_report}"
        );

        let guaranteed_build_output = project::omega(
            guaranteed_scratch.path(),
            &[
                "build",
                "--target",
                target,
                "--build-dir",
                "out",
                "build.omg",
            ],
        );
        let guaranteed_build_report = format!(
            "{}{}",
            String::from_utf8_lossy(&guaranteed_build_output.stdout),
            String::from_utf8_lossy(&guaranteed_build_output.stderr)
        );
        assert!(
            guaranteed_build_output.status.success(),
            "{target} guaranteed cross-build failed: {guaranteed_build_report}"
        );
    }
}

#[cfg(all(
    any(target_os = "linux", target_os = "macos", target_os = "windows"),
    target_arch = "aarch64"
))]
#[test]
fn arch_aarch64_simd_wrappers_agree_between_psi_and_native() {
    let host_target = if cfg!(target_os = "macos") {
        "macos_arm64"
    } else if cfg!(target_os = "windows") {
        "windows_arm64"
    } else {
        "linux_arm64"
    };

    let dispatch_scratch = project::stage(
        "arch-aarch64-simd-dispatch",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/arch_aarch64/positive/simd_dispatch/build.omg"),
            ),
            (
                "main.omg",
                include_str!("../../fixtures/arch_aarch64/positive/simd_dispatch/main.omg"),
            ),
        ],
    );
    let dispatch_output = project::omega(
        dispatch_scratch.path(),
        &[
            "build",
            "--compare-tests",
            "--target",
            host_target,
            "build.omg",
        ],
    );
    let dispatch_report = format!(
        "{}{}",
        String::from_utf8_lossy(&dispatch_output.stdout),
        String::from_utf8_lossy(&dispatch_output.stderr)
    );
    assert!(dispatch_output.status.success(), "{dispatch_report}");
    assert!(
        dispatch_report.lines().any(|line| {
            line.contains("test `layer1_aarch64_simd_dispatch`")
                && line.contains("passed on Psi interpreter, native")
                && line.contains("native/Psi comparison agrees")
        }),
        "{dispatch_report}"
    );

    if cfg!(target_os = "macos") {
        let guaranteed_scratch = project::stage(
            "arch-aarch64-guaranteed-dotprod-pmull",
            &[
                (
                    "build.omg",
                    include_str!(
                        "../../fixtures/arch_aarch64/positive/guaranteed_dotprod_pmull/build.omg"
                    ),
                ),
                (
                    "main.omg",
                    include_str!(
                        "../../fixtures/arch_aarch64/positive/guaranteed_dotprod_pmull/main.omg"
                    ),
                ),
            ],
        );
        let guaranteed_output = project::omega(
            guaranteed_scratch.path(),
            &[
                "build",
                "--compare-tests",
                "--target",
                host_target,
                "build.omg",
            ],
        );
        let guaranteed_report = format!(
            "{}{}",
            String::from_utf8_lossy(&guaranteed_output.stdout),
            String::from_utf8_lossy(&guaranteed_output.stderr)
        );
        assert!(guaranteed_output.status.success(), "{guaranteed_report}");
        assert!(
            guaranteed_report.lines().any(|line| {
                line.contains("test `guaranteed_dotprod_and_pmull`")
                    && line.contains("passed on Psi interpreter, native")
                    && line.contains("native/Psi comparison agrees")
            }),
            "{guaranteed_report}"
        );
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn arch_aarch64_auto_vectorizes_absolute_differences() {
    let scratch = project::stage(
        "arch-aarch64-absolute-difference",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/arch_aarch64/positive/auto_vectorize_sad/build.omg"),
            ),
            (
                "main.omg",
                include_str!("../../fixtures/arch_aarch64/positive/auto_vectorize_sad/main.omg"),
            ),
        ],
    );
    let build = |options: &[&str]| {
        let arguments = [
            &[
                "build",
                "--offline",
                "--every-validator",
                "--target",
                "macos_arm64",
            ][..],
            options,
            &["build.omg"],
        ]
        .concat();
        let output = project::omega(scratch.path(), &arguments);
        let (success, report) = project::status(&output);
        assert!(success, "{report}");
        report
    };
    let report = build(&["--compare-tests"]);
    for test in [
        "byte_pairs_cross_halfword_limit",
        "compare_before_or_after_wrapping",
        "halfword_magnitude_extension",
        "preserve_guard_lanes",
    ] {
        let name = format!("test `{test}`");
        assert!(
            report.lines().any(|line| {
                line.contains(&name) && line.contains("native/Psi comparison agrees")
            }),
            "{report}"
        );
    }

    // Only the kernels are exported. Test setup and assertions cannot
    // supply a matching instruction or specialize the inputs to constants.
    for enabled in [false, true] {
        let mut options = vec!["--profile", "exports", "--build-dir", "exports"];
        if !enabled {
            options.extend(["--disable-optimization", "AutoVectorize"]);
        }
        build(&options);
        let disassembly = std::process::Command::new("otool")
            .arg("-tvV")
            .arg(scratch.path().join("exports/libabsolute_difference.dylib"))
            .output()
            .unwrap();
        assert!(disassembly.status.success(), "{disassembly:?}");
        let text = String::from_utf8(disassembly.stdout).unwrap();
        for instruction in [
            "uabd.16b",
            "uadalp.8h",
            "uaddlv.8h",
            "sabd.4s",
            "uabd.4s",
            "abs.4s",
            "addv.4s",
            "sabd.8h",
            "uadalp.4s",
            "sadalp.4s",
        ] {
            assert_eq!(
                text.lines()
                    .any(|line| line.split_ascii_whitespace().nth(1) == Some(instruction)),
                enabled,
                "{instruction} with AutoVectorize enabled={enabled}\n{text}"
            );
        }
    }
}
