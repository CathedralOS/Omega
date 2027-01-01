// Integration tests for per-target CPU feature policies (`Guaranteed`, `Runtime`, `Disabled`), guarded SIMD/assembly obligations, OS probe linking, native/Psi query agreement, and AArch64 auto-vectorization.

use super::project;

const MIXED_POLICIES_MAIN: &str =
    include_str!("../../fixtures/cpu_features/positive/mixed_policies/main.omg");
const MIXED_POLICIES_BUILD: &str =
    include_str!("../../fixtures/cpu_features/positive/mixed_policies/build.omg");
const CHECK_LINUX_X86_ARGS: &[&str] = &["--check", "--target", "linux_x86_64", "build.omg"];

fn check_linux_x86(case_name: &str, build_source: &str) -> (bool, String) {
    project::check(
        case_name,
        &[
            ("main.omg", MIXED_POLICIES_MAIN),
            ("build.omg", build_source),
        ],
        CHECK_LINUX_X86_ARGS,
    )
}

#[cfg(any(
    all(target_os = "linux", target_arch = "x86_64"),
    all(target_os = "windows", target_arch = "x86_64"),
    all(
        any(target_os = "linux", target_os = "macos", target_os = "windows"),
        target_arch = "aarch64"
    )
))]
fn assert_compare_test_agrees(
    case_prefix: &str,
    build_source: &str,
    main_source: &str,
    target_name: &str,
    test_name: &str,
) {
    let (_scratch, output, report) = project::stage_and_run(
        case_prefix,
        &[("build.omg", build_source), ("main.omg", main_source)],
        &[
            "build",
            "--compare-tests",
            "--target",
            target_name,
            "build.omg",
        ],
    );
    assert!(output.status.success(), "{report}");
    let needle = format!("test `{test_name}`");
    assert!(
        report.lines().any(|line| {
            line.contains(&needle)
                && line.contains("passed on Psi interpreter, native")
                && line.contains("native/Psi comparison agrees")
        }),
        "{report}"
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn find_test_line<'report>(report: &'report str, test_name: &str) -> &'report str {
    let needle = format!("test `{test_name}`");
    report
        .lines()
        .find(|line| line.contains(&needle))
        .unwrap_or_else(|| panic!("{report}"))
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn arm_feature_guard_proves_only_its_true_edge_and_runs_on_the_host_stack() {
    let build_source = include_str!("../../fixtures/cpu_features/positive/hosted_arm/build.omg");
    let source = r#"use {omega}/language/core/hardware/aarch64.omg as chip;
machine guarded() requires |chip|::cpu_supports(|chip|::Feature::DotProd) {}
machine main() {
    match |chip|::cpu_supports(|chip|::Feature::DotProd) {
        true -> guarded(),
        false -> done()
    };
    machine done() {}
}"#;
    let scratch_directory = project::stage(
        "hosted-feature-guard",
        &[("main.omg", source), ("build.omg", build_source)],
    );
    project::assert_omega_succeeds(scratch_directory.path(), &["run", "main.omg"]);
    let native_output =
        project::build_and_run(scratch_directory.path(), &["--offline", "build.omg"]);
    project::assert_output_succeeds(&native_output, "hosted ARM feature guard native run");

    for marker in ["suspends", "blocks", "suspends?", "blocks?"] {
        let marked_source = format!(
            r#"use {{omega}}/language/core/hardware/aarch64.omg as chip;
machine main() {{ let observed: bool8 = {marker} |chip|::cpu_supports(|chip|::Feature::DotProd); }}"#
        );
        let (succeeded, report) = project::check(
            "feature-waiting",
            &[("build.omg", build_source), ("main.omg", &marked_source)],
            &["--check", "build.omg"],
        );
        assert_eq!(succeeded, marker.ends_with('?'), "{marker}: {report}");
        if !succeeded {
            assert!(
                report.contains("CPU feature queries never suspend or block"),
                "{report}"
            );
        }
    }

    let reversed_source = source
        .replace("true -> guarded()", "true -> done()")
        .replace("false -> done()", "false -> guarded()");
    let imitation_source =
        source.replace("{omega}/language/core/hardware/aarch64.omg", "other.omg");
    for invalid_source in [reversed_source, imitation_source] {
        let (succeeded, report) = project::check(
            "unproved-feature",
            &[
                ("build.omg", build_source),
                ("main.omg", &invalid_source),
                (
                    "other.omg",
                    "public data Feature [copy] { case DotProd; }
public machine cpu_supports(feature: Feature) -> bool8 { false }",
                ),
            ],
            &["--check", "build.omg"],
        );
        assert!(
            !succeeded && report.contains("cannot prove requires contract"),
            "{report}"
        );
    }
}

fn arm_policy_build(settings: &[(&str, &str)]) -> String {
    let mut build_source = String::from(
        r#"use {omega}/language/core/hardware/aarch64.omg as chip;
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "feature_policy" };
"#,
    );
    for (index, (feature_name, policy_name)) in settings.iter().enumerate() {
        build_source.push_str(&format!(
            "builder.cpu_features.macos_arm64[{index}] = CpuFeatureSetting::<|chip|::Feature>::Set {{
                feature: |chip|::Feature::{feature_name}, policy: CpuFeaturePolicy::{policy_name}
            }};\n"
        ));
    }
    build_source.push_str("Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);\n}");
    build_source
}

#[test]
fn selected_arm_policy_controls_calls_and_executable_guards() {
    let source = r#"use {omega}/language/core/hardware/aarch64.omg as chip;
machine guarded() crashes? Trap !|chip|::cpu_supports(|chip|::Feature::DotProd) {}
machine main() { guarded(); }"#;
    let probe = "|chip|::cpu_supports(|chip|::Feature::DotProd)";
    let present_source = source.replace(&format!("!{probe}"), probe);
    let dispatch_source = source.replace(
        "guarded();",
        &format!(
            "match {probe} {{ true -> done(), false -> bad() }};
        machine done() {{}}
        machine bad() crashes Trap {{ crash Trap; }}"
        ),
    );
    for (policy_name, program_source, expected_accepted) in [
        ("Guaranteed", source, true),
        ("Guaranteed", present_source.as_str(), false),
        ("Disabled", source, false),
        ("Disabled", present_source.as_str(), true),
        ("Runtime", source, false),
        ("Runtime", present_source.as_str(), false),
        ("Guaranteed", dispatch_source.as_str(), true),
        ("Disabled", dispatch_source.as_str(), false),
        ("Runtime", dispatch_source.as_str(), false),
    ] {
        // The other bound product uses its own policy and must not affect this selection.
        let build_source = arm_policy_build(&[("DotProd", policy_name)]).replace(
            "Build::bind(",
            "Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);\nBuild::bind(",
        );
        let (accepted, report) = project::check(
            "selected-feature-policy",
            &[("build.omg", &build_source), ("main.omg", program_source)],
            &[
                "--emit-psi",
                "checked.psi",
                "--target",
                "macos_arm64",
                "build.omg",
            ],
        );
        assert_eq!(
            accepted, expected_accepted,
            "{policy_name} {program_source}: {report}"
        );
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
    let build_source = format!(
        "use {{omega}}/build/dependency.omg;\n{}",
        arm_policy_build(&[]).replace("Build::bind(", r#"_ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    Build::bind("#),
    );
    let (accepted, report) = project::check(
        "arm-simd-minimum",
        &[("build.omg", &build_source), ("main.omg", source)],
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
    for (policy_name, expected_accepted) in [
        ("Guaranteed", true),
        ("Runtime", false),
        ("Disabled", false),
    ] {
        let build_source = arm_policy_build(&[
            ("DotProd", "Runtime"),
            ("Pmull", "Runtime"),
            ("Sha3", "Runtime"),
            ("Lse", "Runtime"),
            ("Fp16", "Runtime"),
            ("Rdm", "Runtime"),
            ("Crc32", "Runtime"),
            ("Aes", "Runtime"),
            ("Sha2", "Runtime"),
            ("Neon", policy_name),
        ]);
        let (succeeded, report) = project::check(
            "arm-baseline-override",
            &[("build.omg", &build_source), ("main.omg", source)],
            &["--check", "--target", "macos_arm64", "build.omg"],
        );
        assert_eq!(succeeded, expected_accepted, "{policy_name}: {report}");
        if policy_name == "Runtime" {
            assert!(report.contains("uncovered Trap"), "{report}");
        } else if policy_name == "Disabled" {
            assert!(report.contains("disabled CPU feature"), "{report}");
        }
    }
}

#[test]
fn cpu_feature_policies_are_typed_and_evaluated_per_target_row() {
    let (compiled, stderr) = check_linux_x86("cpu-feature-policies", MIXED_POLICIES_BUILD);
    assert!(compiled, "{stderr}");
}

#[test]
fn cpu_feature_policies_refuse_a_feature_from_the_wrong_isa_even_on_an_inactive_row() {
    let (compiled, stderr) = check_linux_x86(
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
        (MIXED_POLICIES_MAIN.to_owned(), true),
        (
            MIXED_POLICIES_MAIN.replace("false -> done()", "false -> unexpected()"),
            false,
        ),
    ] {
        let (_scratch, output, report) = project::stage_and_run(
            "folded-cpu-queries",
            &[("build.omg", MIXED_POLICIES_BUILD), ("main.omg", &source)],
            &[
                "build",
                "--compare-tests",
                "--target",
                "linux_x86_64",
                "build.omg",
            ],
        );
        assert_eq!(output.status.success(), should_pass, "{report}");
        let guaranteed_line = find_test_line(&report, "guaranteed_feature");
        assert!(
            guaranteed_line.contains("passed on Psi interpreter, native")
                && guaranteed_line.contains("native/Psi comparison agrees"),
            "{report}"
        );
        let disabled_line = find_test_line(&report, "disabled_feature");
        let expected_outcome = if should_pass {
            "passed on Psi interpreter, native"
        } else {
            "crashed with Trap"
        };
        assert!(
            disabled_line.contains(expected_outcome)
                && disabled_line.contains("native/Psi comparison agrees"),
            "{report}"
        );
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn runtime_cpu_queries_agree_with_the_host_on_psi_and_native() {
    let build_source =
        MIXED_POLICIES_BUILD.replace("CpuFeaturePolicy::Guaranteed", "CpuFeaturePolicy::Runtime");
    let main_source = MIXED_POLICIES_MAIN.replace("Feature::Avx)", "Feature::Avx2)");
    let (_scratch, output, report) = project::stage_and_run(
        "runtime-cpu-queries",
        &[("build.omg", &build_source), ("main.omg", &main_source)],
        &[
            "build",
            "--compare-tests",
            "--target",
            "linux_x86_64",
            "build.omg",
        ],
    );
    let avx2_available = std::arch::is_x86_feature_detected!("avx2");
    assert_eq!(output.status.success(), avx2_available, "{report}");
    let result_line = find_test_line(&report, "guaranteed_feature");
    assert!(
        result_line.contains("native/Psi comparison agrees")
            && result_line.contains(if avx2_available {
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
    let build_source = include_str!("../../fixtures/cpu_features/positive/guarded_simd/build.omg");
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
    for (case_name, program_source, policy_name, expected_accepted) in [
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
        let policy_build = build_source.replace(
            "CpuFeaturePolicy::Runtime",
            &format!("CpuFeaturePolicy::{policy_name}"),
        );
        let (compiled, report) = project::check(
            case_name,
            &[("main.omg", program_source), ("build.omg", &policy_build)],
            CHECK_LINUX_X86_ARGS,
        );
        assert_eq!(compiled, expected_accepted, "{case_name}: {report}");
    }
}

#[test]
fn joined_cpu_guards_prove_the_same_disjunction_through_bool_and_negation() {
    let any =
        "|x86|::cpu_supports(|x86|::Feature::Ssse3) || |arm|::cpu_supports(|arm|::Feature::Neon)";
    let third = "|x86|::cpu_supports(|x86|::Feature::Popcnt)";
    let build_source = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "joined_guards" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#;
    // `cpu_supports` returns `bool8`, while these joins are unsized `bool`.
    let negated = format!("match !({any}) {{ true -> 0u64, false -> vector(value) }}");
    let ordered = format!("match {{ !({any}) -> 0u64, value > 7u64 -> 1u64, _ -> vector(value) }}");
    let bound = "match found { false -> 0u64, true -> vector(value) }".to_owned();
    let three =
        format!("match !({any} || {third}) {{ true -> 0u64, false -> any_of_three(value) }}");
    let inverted = negated.replace(
        "true -> 0u64, false -> vector",
        "false -> 0u64, true -> vector",
    );
    let inverted_bound = bound.replace(
        "false -> 0u64, true -> vector",
        "true -> 0u64, false -> vector",
    );
    let weaker = three.replace("any_of_three", "vector");
    for (case_name, dispatch, expected_accepted) in [
        ("negated", &negated, true),
        ("ordered", &ordered, true),
        ("bound", &bound, true),
        ("three", &three, true),
        ("inverted", &inverted, false),
        ("inverted_bound", &inverted_bound, false),
        ("weaker", &weaker, false),
    ] {
        let source = format!(
            "use {{omega}}/language/core/hardware/x86_64.omg as x86;
use {{omega}}/language/core/hardware/aarch64.omg as arm;
machine vector(value: u64) -> u64 requires {any} {{ value }}
machine any_of_three(value: u64) -> u64 requires {any} || {third} {{ value }}
machine dispatch(value: u64) -> u64 {{
    let found: bool = {any};
    let outcome: u64 = {dispatch};
    outcome
}}
machine main() {{ _ = dispatch(3u64); }}"
        );
        let (compiled, report) = project::check(
            case_name,
            &[("main.omg", &source), ("build.omg", build_source)],
            CHECK_LINUX_X86_ARGS,
        );
        assert_eq!(compiled, expected_accepted, "{case_name}: {report}");
        if !expected_accepted {
            assert!(
                report.contains("cannot prove requires contract for call vector"),
                "{case_name}: {report}"
            );
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn cpu_feature_dispatch_executes_the_expected_vector_or_fallback() {
    assert_compare_test_agrees(
        "cpu-feature-dispatch",
        include_str!("../../fixtures/cpu_features/positive/guarded_simd/build.omg"),
        include_str!("../../fixtures/cpu_features/positive/guarded_simd/main.omg"),
        "linux_x86_64",
        "dispatch_result",
    );
}

#[test]
fn hosted_aarch64_cpu_queries_link_the_target_os_probe() {
    let source = include_str!("../../fixtures/cpu_features/positive/hosted_arm/main.omg");
    let build_source = include_str!("../../fixtures/cpu_features/positive/hosted_arm/build.omg");
    for (target_name, probe_symbol) in [
        ("linux_arm64", "getauxval"),
        ("macos_arm64", "_sysctlbyname"),
        ("windows_arm64", "IsProcessorFeaturePresent"),
    ] {
        let scratch_directory = project::stage(
            "arm-cpu-query",
            &[("main.omg", source), ("build.omg", build_source)],
        );
        project::assert_omega_succeeds(
            scratch_directory.path(),
            &[
                "build",
                "--target",
                target_name,
                "--build-dir",
                "out",
                "build.omg",
            ],
        );
        let binary_name = if target_name == "windows_arm64" {
            "arm_probe.exe"
        } else {
            "arm_probe"
        };
        let image_bytes =
            std::fs::read(scratch_directory.path().join("out").join(binary_name)).unwrap();
        assert!(
            image_bytes
                .windows(probe_symbol.len())
                .any(|window| window == probe_symbol.as_bytes()),
            "{target_name} lacks {probe_symbol}"
        );
    }
}

#[test]
fn arch_x86_64_missing_feature_precondition_is_refused_at_compile_time() {
    let build_source =
        include_str!("../../fixtures/arch_x86_64/negative/missing_feature_guard/build.omg");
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
            &[("main.omg", source), ("build.omg", build_source)],
            CHECK_LINUX_X86_ARGS,
        );
        assert!(
            !compiled,
            "{case_name} should be refused without CPU feature precondition: {report}"
        );
    }
}

#[test]
fn arch_x86_64_simd_dispatch_and_guaranteed_policy_check() {
    let cases = [
        (
            "dispatch",
            include_str!("../../fixtures/arch_x86_64/positive/simd_dispatch/build.omg"),
            include_str!("../../fixtures/arch_x86_64/positive/simd_dispatch/main.omg"),
        ),
        (
            "guaranteed",
            include_str!("../../fixtures/arch_x86_64/positive/guaranteed_avx2/build.omg"),
            include_str!("../../fixtures/arch_x86_64/positive/guaranteed_avx2/main.omg"),
        ),
    ];
    for target_name in ["linux_x86_64", "windows_x86_64"] {
        for (label, build_source, main_source) in cases {
            let (succeeded, report) = project::check(
                &format!("arch-x86-64-{label}-{target_name}"),
                &[("main.omg", main_source), ("build.omg", build_source)],
                &["--check", "--target", target_name, "build.omg"],
            );
            assert!(succeeded, "{target_name} {label} failed: {report}");
        }
    }
}

#[cfg(all(
    any(target_os = "linux", target_os = "windows"),
    target_arch = "x86_64"
))]
#[test]
fn arch_x86_64_simd_wrappers_agree_between_psi_and_native() {
    let host_target = project::host_target_name();
    assert_compare_test_agrees(
        "arch-x86-64-simd-dispatch",
        include_str!("../../fixtures/arch_x86_64/positive/simd_dispatch/build.omg"),
        include_str!("../../fixtures/arch_x86_64/positive/simd_dispatch/main.omg"),
        host_target,
        "layer1_x86_64_simd_dispatch",
    );
    if std::arch::is_x86_feature_detected!("avx2") && std::arch::is_x86_feature_detected!("fma") {
        assert_compare_test_agrees(
            "arch-x86-64-guaranteed-avx2",
            include_str!("../../fixtures/arch_x86_64/positive/guaranteed_avx2/build.omg"),
            include_str!("../../fixtures/arch_x86_64/positive/guaranteed_avx2/main.omg"),
            host_target,
            "guaranteed_avx2_and_fma",
        );
    }
}

#[test]
fn arch_aarch64_missing_feature_precondition_is_refused_at_compile_time() {
    let build_source =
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
    for target_name in ["linux_arm64", "windows_arm64"] {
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
                &format!("{case_name}-{target_name}"),
                &[("main.omg", source), ("build.omg", build_source)],
                &["--check", "--target", target_name, "build.omg"],
            );
            assert!(
                !compiled,
                "{case_name} on {target_name} should be refused without CPU feature precondition: {report}"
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

    for target_name in ["linux_arm64", "macos_arm64", "windows_arm64"] {
        let dispatch_scratch = project::stage(
            &format!("arch-aarch64-dispatch-{target_name}"),
            &[("main.omg", dispatch_main), ("build.omg", dispatch_build)],
        );
        let dispatch_check_args: &[&str] = if target_name == "macos_arm64" {
            &["run", "--tests", "--target", target_name, "build.omg"]
        } else {
            &["--check", "--target", target_name, "build.omg"]
        };
        project::assert_omega_succeeds(dispatch_scratch.path(), dispatch_check_args);
        project::assert_omega_succeeds(
            dispatch_scratch.path(),
            &[
                "build",
                "--target",
                target_name,
                "--build-dir",
                "out",
                "build.omg",
            ],
        );

        let guaranteed_scratch = project::stage(
            &format!("arch-aarch64-guaranteed-{target_name}"),
            &[
                ("main.omg", guaranteed_main),
                ("build.omg", guaranteed_build),
            ],
        );
        project::assert_omega_succeeds(
            guaranteed_scratch.path(),
            &["run", "--tests", "--target", target_name, "build.omg"],
        );
        project::assert_omega_succeeds(
            guaranteed_scratch.path(),
            &[
                "build",
                "--target",
                target_name,
                "--build-dir",
                "out",
                "build.omg",
            ],
        );
    }
}

#[cfg(all(
    any(target_os = "linux", target_os = "macos", target_os = "windows"),
    target_arch = "aarch64"
))]
#[test]
fn arch_aarch64_simd_wrappers_agree_between_psi_and_native() {
    let host_target = project::host_target_name();
    assert_compare_test_agrees(
        "arch-aarch64-simd-dispatch",
        include_str!("../../fixtures/arch_aarch64/positive/simd_dispatch/build.omg"),
        include_str!("../../fixtures/arch_aarch64/positive/simd_dispatch/main.omg"),
        host_target,
        "layer1_aarch64_simd_dispatch",
    );
    if cfg!(target_os = "macos") {
        assert_compare_test_agrees(
            "arch-aarch64-guaranteed-dotprod-pmull",
            include_str!("../../fixtures/arch_aarch64/positive/guaranteed_dotprod_pmull/build.omg"),
            include_str!("../../fixtures/arch_aarch64/positive/guaranteed_dotprod_pmull/main.omg"),
            host_target,
            "guaranteed_dotprod_and_pmull",
        );
    }
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn arch_aarch64_auto_vectorizes_absolute_differences() {
    let scratch_directory = project::stage(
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
    let run_build = |extra_options: &[&str]| {
        let arguments = [
            &[
                "build",
                "--offline",
                "--every-validator",
                "--target",
                "macos_arm64",
            ][..],
            extra_options,
            &["build.omg"],
        ]
        .concat();
        project::assert_omega_succeeds(scratch_directory.path(), &arguments)
    };
    let report = run_build(&["--compare-tests"]);
    for test_name in [
        "byte_pairs_cross_halfword_limit",
        "compare_before_or_after_wrapping",
        "halfword_magnitude_extension",
        "preserve_guard_lanes",
    ] {
        let needle = format!("test `{test_name}`");
        assert!(
            report.lines().any(|line| {
                line.contains(&needle) && line.contains("native/Psi comparison agrees")
            }),
            "{report}"
        );
    }

    // Only the kernels are exported. Test setup and assertions cannot
    // supply a matching instruction or specialize the inputs to constants.
    for (profile, auto_vectorize_enabled) in [("scalar", false), ("exports", true)] {
        run_build(&["--profile", profile, "--build-dir", "exports"]);
        let disassembly = std::process::Command::new("otool")
            .arg("-tvV")
            .arg(
                scratch_directory
                    .path()
                    .join("exports/libabsolute_difference.dylib"),
            )
            .output()
            .unwrap();
        assert!(disassembly.status.success(), "{disassembly:?}");
        let disassembly_text = String::from_utf8(disassembly.stdout).unwrap();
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
                disassembly_text
                    .lines()
                    .any(|line| line.split_ascii_whitespace().nth(1) == Some(instruction)),
                auto_vectorize_enabled,
                "{instruction} with AutoVectorize enabled={auto_vectorize_enabled}\n{disassembly_text}"
            );
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn linux_x86_64_disabled_avx_emits_no_vex_instructions_and_agrees_with_psi() {
    let main_source = r#"public data Block [copy] {
    words: [u64; 4];
    tail: [u8; 32];
}

public machine pack_and_extract(seed: u64, salt: u64) -> Block {
    let low: u64 = seed ^ 0x1122_3344_5566_7788u64;
    let high: u64 = salt ^ 0x8877_6655_4433_2211u64;
    let low_byte: u8 = (seed & 255u64) as u8;
    let splat8: [u8; 8] = [
        low_byte, low_byte, low_byte, low_byte, low_byte, low_byte, low_byte, low_byte
    ];
    mutable scratch: [u8; 64];
    fill_bytes(0u64, low_byte, @mutable scratch);
    let fold_sum: u64 = sum_bytes(0u64, 0u64, @scratch);
    mutable block: Block = Block {
        words: [low, high, low ^ high, fold_sum ^ (splat8[7] as u64)],
        tail: [
            0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
            0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
            0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
            0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8
        ]
    };
    block.tail[0] = (block.words[0] & 255u64) as u8;
    block.tail[1] = (block.words[1] & 255u64) as u8;
    block.tail[2] = (block.words[2] & 255u64) as u8;
    block.tail[3] = (block.words[3] & 255u64) as u8;
    block
}

machine fill_bytes(index: u64, value: u8, buffer: @mutable [u8; 64])
    requires index <= 64u64
    terminates by 64u64 - index
{
    transition index < 64u64 {
        true -> step(index, value, buffer),
        false -> done()
    }

    machine step(current: u64, byte_value: u8, target_buffer: @mutable [u8; 64])
        requires current < 64u64
        terminates by 64u64 - current
    {
        target_buffer[current] = byte_value;
        fill_bytes(current + 1u64, byte_value, target_buffer)
    }

    machine done() {}
}

machine sum_bytes(index: u64, total: u64, buffer: @[u8; 64]) -> u64
    requires index <= 64u64
    requires total <= index * 255u64
    terminates by 64u64 - index
{
    transition index < 64u64 {
        true -> step(index, total, buffer),
        false -> done(total)
    }

    machine step(current: u64, running: u64, source_buffer: @[u8; 64]) -> u64
        requires current < 64u64
        requires running <= current * 255u64
        terminates by 64u64 - current
    {
        let next_total: u64 = running + (source_buffer[current] as u64);
        sum_bytes(current + 1u64, next_total, source_buffer)
    }

    machine done(result_value: u64) -> u64 { result_value }
}

public machine main() {
    _ = pack_and_extract(42u64, 99u64);
}

public trait DisabledAvx {
    machine check()
        crashes? Trap;
}

machine pack_and_extract_agrees()
    satisfies DisabledAvx::check
    crashes? Trap
{
    let block: Block = pack_and_extract(42u64, 99u64);
    let expected_low: u64 = 42u64 ^ 0x1122_3344_5566_7788u64;
    let expected_high: u64 = 99u64 ^ 0x8877_6655_4433_2211u64;
    let expected_sum: u64 = (64u64 * 42u64) ^ 42u64;
    let matches_all: bool8 = block.words[0] == expected_low
        && block.words[1] == expected_high
        && block.words[2] == (expected_low ^ expected_high)
        && block.words[3] == expected_sum
        && block.tail[0] == ((expected_low & 255u64) as u8)
        && block.tail[1] == ((expected_high & 255u64) as u8)
        && block.tail[2] == (((expected_low ^ expected_high) & 255u64) as u8)
        && block.tail[3] == ((expected_sum & 255u64) as u8);
    transition matches_all {
        true -> ok(),
        false -> fail()
    }

    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;
    let make_lib_build = |policy_name: &str| {
        format!(
            r#"use main.omg as app;
use {{omega}}/language/core/hardware/x86_64.omg as x86;
use {{omega}}/language/core/process/external_binding.omg as native;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::SharedLibrary {{ name: "vex_gate" }};
    builder.cpu_features.linux_x86_64[0] = CpuFeatureSetting::<|x86|::Feature>::Set {{
        feature: |x86|::Feature::Avx,
        policy: CpuFeaturePolicy::{policy_name}
    }};
    builder.cpu_features.linux_x86_64[1] = CpuFeatureSetting::<|x86|::Feature>::Set {{
        feature: |x86|::Feature::Avx2,
        policy: CpuFeaturePolicy::{policy_name}
    }};
    Build::export_native::<|app|::pack_and_extract>(
        builder,
        linux_x86_64,
        |native|::ForeignExport::ElfVersioned {{ symbol: "pack_and_extract", version: "", section: "" }}
    );
}}
"#
        )
    };
    let make_app_build = |policy_name: &str| {
        format!(
            r#"use main.omg as app;
use {{omega}}/language/core/hardware/x86_64.omg as x86;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "vex_gate" }};
    builder.cpu_features.linux_x86_64[0] = CpuFeatureSetting::<|x86|::Feature>::Set {{
        feature: |x86|::Feature::Avx,
        policy: CpuFeaturePolicy::{policy_name}
    }};
    builder.cpu_features.linux_x86_64[1] = CpuFeatureSetting::<|x86|::Feature>::Set {{
        feature: |x86|::Feature::Avx2,
        policy: CpuFeaturePolicy::{policy_name}
    }};
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    _ = builder.tests.group::<|app|::DisabledAvx::check>();
}}
"#
        )
    };

    let collect_vex_lines = |binary_path: &std::path::Path| -> Vec<String> {
        let disassembly = std::process::Command::new("objdump")
            .arg("-d")
            .arg(binary_path)
            .output()
            .unwrap();
        assert!(disassembly.status.success(), "{disassembly:?}");
        let disassembly_text = String::from_utf8(disassembly.stdout).unwrap();
        disassembly_text
            .lines()
            .filter(|line| {
                let mut columns = line.split('\t');
                let _address = columns.next();
                let Some(hex_bytes) = columns.next() else {
                    return false;
                };
                matches!(
                    hex_bytes.split_ascii_whitespace().next(),
                    Some("c4" | "c5" | "62")
                )
            })
            .map(str::to_owned)
            .collect()
    };

    let disabled_lib_build = make_lib_build("Disabled");
    let disabled_scratch = project::stage(
        "linux-x86-disabled-avx",
        &[
            ("main.omg", main_source),
            ("build.omg", &disabled_lib_build),
        ],
    );
    project::assert_omega_succeeds(
        disabled_scratch.path(),
        &[
            "build",
            "--offline",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    let disabled_vex_lines = collect_vex_lines(&disabled_scratch.path().join("out/libvex_gate.so"));
    assert!(
        disabled_vex_lines.is_empty(),
        "linux_x86_64 build with Avx/Avx2 Disabled must not emit any VEX/EVEX instructions:\n{}",
        disabled_vex_lines.join("\n")
    );
    assert_compare_test_agrees(
        "linux-x86-disabled-avx-compare",
        &make_app_build("Disabled"),
        main_source,
        "linux_x86_64",
        "pack_and_extract_agrees",
    );

    // Positive twin: with Avx/Avx2 Guaranteed, VEX instructions are emitted.
    let guaranteed_lib_build = make_lib_build("Guaranteed");
    let guaranteed_scratch = project::stage(
        "linux-x86-guaranteed-avx",
        &[
            ("main.omg", main_source),
            ("build.omg", &guaranteed_lib_build),
        ],
    );
    project::assert_omega_succeeds(
        guaranteed_scratch.path(),
        &[
            "build",
            "--offline",
            "--target",
            "linux_x86_64",
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    let guaranteed_vex_lines =
        collect_vex_lines(&guaranteed_scratch.path().join("out/libvex_gate.so"));
    assert!(
        !guaranteed_vex_lines.is_empty(),
        "positive twin with Avx/Avx2 Guaranteed should emit VEX instructions"
    );
    if std::arch::is_x86_feature_detected!("avx2") {
        assert_compare_test_agrees(
            "linux-x86-guaranteed-avx-compare",
            &make_app_build("Guaranteed"),
            main_source,
            "linux_x86_64",
            "pack_and_extract_agrees",
        );
    }
}

#[test]
fn aarch64_dit_and_sb_have_independent_policies_and_hosted_probes() {
    let require_dit = r#"use {omega}/language/core/hardware/aarch64.omg as chip;
machine guarded() requires |chip|::cpu_supports(|chip|::Feature::Dit) {}
machine main() { guarded(); }"#;
    let require_sb = r#"use {omega}/language/core/hardware/aarch64.omg as chip;
machine guarded() requires |chip|::cpu_supports(|chip|::Feature::Sb) {}
machine main() { guarded(); }"#;

    // Neither Dit nor Sb implies the other, and neither is in the macos_arm64 baseline.
    for (settings, source, expected_accepted) in [
        (&[][..], require_dit, false),
        (&[][..], require_sb, false),
        (&[("Dit", "Guaranteed")][..], require_dit, true),
        (&[("Dit", "Guaranteed")][..], require_sb, false),
        (&[("Sb", "Guaranteed")][..], require_dit, false),
        (&[("Sb", "Guaranteed")][..], require_sb, true),
        (
            &[("Dit", "Guaranteed"), ("Sb", "Disabled")][..],
            require_dit,
            true,
        ),
        (
            &[("Dit", "Guaranteed"), ("Sb", "Disabled")][..],
            require_sb,
            false,
        ),
    ] {
        let build_source = arm_policy_build(settings);
        let (succeeded, report) = project::check(
            "arm-dit-sb-policy",
            &[("build.omg", &build_source), ("main.omg", source)],
            &["--check", "--target", "macos_arm64", "build.omg"],
        );
        assert_eq!(succeeded, expected_accepted, "{settings:?}: {report}");
    }

    // Native hosted probes compile cleanly across Linux, macOS, and Windows ARM64,
    // and execute natively on macOS Apple Silicon hosts.
    let probe_source = r#"use {omega}/language/core/hardware/aarch64.omg as chip;
machine main() crashes? Trap {
    let dit: bool8 = |chip|::cpu_supports(|chip|::Feature::Dit);
    let sb: bool8 = |chip|::cpu_supports(|chip|::Feature::Sb);
    match dit && sb {
        true -> ok(),
        false -> fail()
    };
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}"#;
    let build_source = arm_policy_build(&[]);
    let scratch = project::stage(
        "arm-dit-sb-probe",
        &[("build.omg", &build_source), ("main.omg", probe_source)],
    );
    project::assert_omega_succeeds(
        scratch.path(),
        &[
            "build",
            "--offline",
            "--every-validator",
            "--target",
            "macos_arm64",
            "--build-dir",
            "out",
            "build.omg",
        ],
    );
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        let output = project::build_and_run(scratch.path(), &["--offline", "build.omg"]);
        project::assert_output_succeeds(&output, "hosted ARM64 Dit + Sb native probe");
    }
}
