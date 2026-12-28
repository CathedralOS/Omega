// We verify that target-realized floating-point operations, `FloatMeaning` helper contracts, and
// optimized scalar float loops agree between native builds and Psi while rejecting wrong rounding
// contracts and unsupported target operations.

#[path = "../../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../../support/project.rs"]
mod project;

const FIVE_HOSTED_TARGETS: &[&str] = &[
    "windows_x86_64",
    "linux_x86_64",
    "linux_arm64",
    "macos_arm64",
    "macos_x86_64",
];

const FLOAT_MEANING_IMPORTS: &str = "use {omega}/language/core/proof/foundation.omg as proof;\n\
use {omega}/language/core/float/float_format.omg;\n\
use {omega}/language/core/float/float_meaning.omg;\n\
use {omega}/language/core/float/float_operations.omg;\n\
use {omega}/language/core/math/math.omg;\n";

fn float_application_manifest(
    product_name: &str,
    enabled_optimizations: &[&str],
    extra_statements: &str,
) -> String {
    build_manifest::hosted_application_manifest(
        product_name,
        "|app|::entry_start",
        FIVE_HOSTED_TARGETS,
        &[],
        enabled_optimizations,
        &[],
        extra_statements,
    )
}

fn f64_meaning(value: &str) -> String {
    format!("|float_operations|::F64::meaning({value})")
}

fn f64_unary_semantics(operation: &str, value: &str) -> String {
    format!(
        "|float_operations|::FloatSemantics::{operation}(|float_format|::FloatFormat::BINARY64, {})",
        f64_meaning(value)
    )
}

fn f64_identity_clause(expected_meaning: &str) -> String {
    format!(
        "|proof|::Identity::<|float_meaning|::FloatMeaning>({}, {expected_meaning})",
        f64_meaning("result")
    )
}

fn f64_abs_ensures_clause(parameter: &str) -> String {
    format!(
        "({parameter} == 0.0 && {}) || ({parameter} < 0.0 && {}) || ({parameter} != 0.0 && !({parameter} < 0.0) && {})",
        f64_identity_clause(&f64_meaning("0.0")),
        f64_identity_clause(&f64_unary_semantics("negate", parameter)),
        f64_identity_clause(&f64_meaning(parameter)),
    )
}

fn f64_hypot_ensures_clause() -> String {
    f64_identity_clause(
        "|float_operations|::FloatSemantics::square_root(\
         |float_format|::FloatFormat::BINARY64, \
         |float_operations|::FloatSemantics::add(\
         |float_format|::FloatFormat::BINARY64, \
         |float_operations|::FloatSemantics::multiply(\
         |float_format|::FloatFormat::BINARY64, \
         |float_operations|::F64::meaning(a), \
         |float_operations|::F64::meaning(a)), \
         |float_operations|::FloatSemantics::multiply(\
         |float_format|::FloatFormat::BINARY64, \
         |float_operations|::F64::meaning(b), \
         |float_operations|::F64::meaning(b))))",
    )
}

fn assert_native_and_psi_agree(
    directory_prefix: &str,
    build_source: &str,
    main_source: &str,
    extra_build_arguments: &[&str],
    compare_stdout: bool,
) -> String {
    let scratch_directory = project::stage(
        directory_prefix,
        &[("build.omg", build_source), ("main.omg", main_source)],
    );
    let mut command = project::omega_command(scratch_directory.path());
    command
        .arg("build")
        .args(extra_build_arguments)
        .arg("build.omg");
    let built = project::build_and_run_command(&mut command);
    project::assert_output_succeeds(&built.compiler, "native build failed");
    let native_execution = built
        .execution
        .expect("native executable must run when build succeeds");
    project::assert_output_succeeds(
        &native_execution,
        &format!(
            "native executable failed with {:?}",
            native_execution.status.code()
        ),
    );

    let psi_output = project::omega(scratch_directory.path(), &["run", "build.omg"]);
    project::assert_output_succeeds(&psi_output, "Psi execution failed");
    assert_eq!(native_execution.status.code(), psi_output.status.code());
    if compare_stdout {
        assert_eq!(native_execution.stdout, psi_output.stdout);
    }
    built.report
}

#[test]
fn checked_machine_multiply_then_add_agrees_between_native_and_psi_and_reports_admissions() {
    let build_report = assert_native_and_psi_agree(
        "target_realized_checked_float_positive",
        &float_application_manifest("checked_float_multiply_then_add", &[], ""),
        r#"use {omega}/language/core/float/float_operations.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/process/process_exit_native.omg;

// (1 + eps)^2 - (1 + 2*eps) rounds to exact 0.0 under two-rounding
// multiply_then_add, whereas fused_multiply_add leaves eps^2 > 0.
machine entry_start() reaches |process_exit|::ProcessExit {
    let next32: f32 = 1.00000011920928955078125;
    let cancel32: f32 = 0.0f32 - 1.0000002384185791015625;
    let separate32: f32 = |float_operations|::F32::multiply_then_add(next32, next32, cancel32);
    let sum32: f32 = |float_operations|::F32::multiply_then_add(3.0f32, 4.0f32, 5.0f32);

    let next64: f64 = 1.0000000000000002220446049250313080847263336181640625;
    let cancel64: f64 = 0.0 - 1.000000000000000444089209850062616169452667236328125;
    let separate64: f64 = |float_operations|::F64::multiply_then_add(next64, next64, cancel64);
    let sum64: f64 = |float_operations|::F64::multiply_then_add(3.0, 4.0, 5.0);

    transition separate32 == 0.0f32 && sum32 == 17.0f32 && separate64 == 0.0 && sum64 == 17.0 {
        true -> pass(),
        false -> fail()
    }
    machine pass() { |process_exit_native|::ProcessExitPrimitive(0); }
    machine fail() { |process_exit_native|::ProcessExitPrimitive(1); }
}
"#,
        &[],
        true,
    );

    for expected_line in [
        "float-realization F32::multiply_then_add: checked-machine FloatSoftware::multiply_then_add_f32 (isa: baseline, controls: canonical-controls)",
        "float-realization F64::multiply_then_add: checked-machine FloatSoftware::multiply_then_add_f64 (isa: baseline, controls: canonical-controls)",
        "float-realization Float::multiply(f32): catalog-intrinsic (isa: baseline, controls: canonical-controls)",
        "float-realization Float::add(f32): catalog-intrinsic (isa: baseline, controls: canonical-controls)",
        "float-realization Float::multiply(f64): catalog-intrinsic (isa: baseline, controls: canonical-controls)",
        "float-realization Float::add(f64): catalog-intrinsic (isa: baseline, controls: canonical-controls)",
    ] {
        assert!(
            build_report.lines().any(|line| line == expected_line),
            "build report missing expected float realization `{expected_line}`:\n{build_report}"
        );
    }
}

#[test]
fn checked_machine_wrong_rounding_contract_is_refused() {
    let build_source = float_application_manifest(
        "wrong_float_contract",
        &[],
        "    builder.x86_deployment_features = X86DeploymentFeatures::AvxFma3;\n",
    );
    let main_source = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/float/float_format.omg;
use {omega}/language/core/float/float_meaning.omg;
use {omega}/language/core/float/float_operations.omg;

// Fused multiply-add performs one rounding and must never prove the
// two-rounding FloatSemantics::multiply_then_add contract.
machine wrong_multiply_then_add(left: f64, right: f64, addend: f64) -> f64
reaches none
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::Float::meaning64(result),
    |float_meaning|::FloatSemantics::multiply_then_add(
        |float_format|::FloatFormat::BINARY64,
        |float_operations|::Float::meaning64(left),
        |float_operations|::Float::meaning64(right),
        |float_operations|::Float::meaning64(addend)
    )
)
{ |float_operations|::F64::fused_multiply_add(left, right, addend) }

machine entry_start() { let _value: f64 = wrong_multiply_then_add(1.5, 2.0, 3.0); }
"#;
    let (accepted, stderr) = project::check(
        "target_realized_checked_float_wrong_contract",
        &[("build.omg", &build_source), ("main.omg", main_source)],
        &["check", "build.omg"],
    );
    assert!(
        !accepted,
        "wrong rounding contract unexpectedly compiled:\n{stderr}"
    );
}

#[test]
fn unsupported_canonical_float_operation_names_operation_and_target_constraint() {
    let build_source = float_application_manifest("unsupported_float", &[], "");
    project::stage_and_assert_omega_refused(
        "target_realized_unsupported_float",
        &[
            ("build.omg", &build_source),
            (
                "main.omg",
                "use {omega}/language/core/float/float_operations.omg;\n\
                 machine entry_start() { let _value: f64 = |float_operations|::F64::fused_multiply_add_toward_zero(1.5, 2.0, 3.0); }\n",
            ),
        ],
        &["build", "--target", "linux_x86_64", "build.omg"],
        &[
            "F64::fused_multiply_add_toward_zero",
            "linux_x86_64",
            "no realization on target",
        ],
    );
}

#[test]
fn float_meaning_clauses_derive_from_helper_bodies_including_abs_f64_and_sqrt_f64() {
    let sqrt_clause = f64_identity_clause(&f64_unary_semantics("square_root", "x"));
    let neg_clause = f64_identity_clause(&f64_unary_semantics("negate", "x"));
    let zero_clause = f64_identity_clause(&f64_meaning("0.0"));
    let identity_clause = f64_identity_clause(&f64_meaning("x"));
    let abs_x_clause = f64_abs_ensures_clause("x");
    let abs_value_clause = f64_abs_ensures_clause("value");
    let hypot_clause = f64_hypot_ensures_clause();

    // Helpers prove their `Identity<FloatMeaning>` postconditions from their
    // bodies, and callers compose those contracts across calls.
    let main_source = format!(
        "{FLOAT_MEANING_IMPORTS}\
         use {{omega}}/language/core/process/process_exit.omg;\n\
         use {{omega}}/language/core/process/process_exit_native.omg;\n\
         machine own_sqrt(x: f64) -> f64 ensures {sqrt_clause} {{ |math|::sqrt_f64(x) }}\n\
         machine own_abs(x: f64) -> f64 ensures {abs_x_clause} {{ |math|::abs_f64(x) }}\n\
         machine my_abs(value: f64) -> f64 ensures {abs_value_clause} {{\n\
             transition {{ value == 0.0 -> (0.0), value < 0.0 -> (|float_operations|::F64::negate(value)), _ -> (value) }}\n\
         }}\n\
         machine hypot(a: f64, b: f64) -> f64 ensures {hypot_clause} {{\n\
             let aa: f64 = a * a; let bb: f64 = b * b; let sum: f64 = aa + bb; |math|::sqrt_f64(sum)\n\
         }}\n\
         machine check_own_sqrt(x: f64) -> f64 ensures {sqrt_clause} {{ own_sqrt(x) }}\n\
         machine check_abs_neg(x: f64) -> f64 requires x < 0.0 ensures {neg_clause} {{ |math|::abs_f64(x) }}\n\
         machine check_abs_zero(x: f64) -> f64 requires x == 0.0 ensures {zero_clause} {{ own_abs(x) }}\n\
         machine check_abs_pos(x: f64) -> f64 requires x > 0.0 ensures {identity_clause} {{ own_abs(x) }}\n\
         machine check_my_abs_neg(x: f64) -> f64 requires x < 0.0 ensures {neg_clause} {{ my_abs(x) }}\n\
         machine check_my_abs_zero(x: f64) -> f64 requires x == 0.0 ensures {zero_clause} {{ my_abs(x) }}\n\
         machine check_my_abs_pos(x: f64) -> f64 requires x > 0.0 ensures {identity_clause} {{ my_abs(x) }}\n\
         machine check_hypot(a: f64, b: f64) -> f64 ensures {hypot_clause} {{ hypot(a, b) }}\n\
         machine entry_start() reaches |process_exit|::ProcessExit {{\n\
             let s: f64 = check_own_sqrt(9.0);\n\
             let a_neg: f64 = check_abs_neg(-4.0);\n\
             let a_zero: f64 = check_abs_zero(-0.0);\n\
             let a_pos: f64 = check_abs_pos(5.0);\n\
             let m_neg: f64 = check_my_abs_neg(-7.0);\n\
             let m_zero: f64 = check_my_abs_zero(-0.0);\n\
             let m_pos: f64 = check_my_abs_pos(8.0);\n\
             let h: f64 = check_hypot(3.0, 4.0);\n\
             transition s == 3.0 && a_neg == 4.0 && a_zero == 0.0 && a_pos == 5.0 && m_neg == 7.0 && m_zero == 0.0 && m_pos == 8.0 && h == 5.0 {{\n\
                 true -> pass(), false -> fail()\n\
             }}\n\
             machine pass() {{ |process_exit_native|::ProcessExitPrimitive(0); }}\n\
             machine fail() {{ |process_exit_native|::ProcessExitPrimitive(1); }}\n\
         }}\n"
    );
    assert_native_and_psi_agree(
        "float_meaning_helper_body_positive",
        &float_application_manifest("float_meaning_helpers", &[], ""),
        &main_source,
        &[],
        true,
    );
}

#[test]
fn false_float_meaning_clauses_on_abs_f64_sqrt_f64_and_helpers_are_rejected() {
    let build_source = float_application_manifest("bad_float_meaning", &[], "");
    let identity_x = f64_identity_clause(&f64_meaning("x"));
    let negate_x = f64_identity_clause(&f64_unary_semantics("negate", "x"));
    let sqrt_x = f64_identity_clause(&f64_unary_semantics("square_root", "x"));
    let my_abs_helper = "machine my_abs(value: f64) -> f64 {\n\
                             transition { value == 0.0 -> (0.0), value < 0.0 -> (|float_operations|::F64::negate(value)), _ -> (value) }\n\
                         }\n";

    let cases: [(&str, &str, &str, &str, &str, &str); 6] = [
        (
            "abs_without_guard",
            "",
            "",
            &identity_x,
            "|math|::abs_f64(x)",
            "-1.0",
        ),
        (
            "abs_wrong_sign_when_positive",
            "",
            "requires x > 0.0",
            &negate_x,
            "|math|::abs_f64(x)",
            "2.0",
        ),
        (
            "abs_nonneg_signed_zero_not_identity",
            "",
            "requires x >= 0.0",
            &identity_x,
            "|math|::abs_f64(x)",
            "-0.0",
        ),
        (
            "own_sqrt_claiming_raw_input",
            "machine own_sqrt(x: f64) -> f64 { |math|::sqrt_f64(x) }\n",
            "",
            &identity_x,
            "own_sqrt(x)",
            "4.0",
        ),
        (
            "my_abs_zero_not_negate_of_pos_zero",
            my_abs_helper,
            "requires x == 0.0",
            &negate_x,
            "my_abs(x)",
            "0.0",
        ),
        (
            "fake_sqrt_helper_body_rejected",
            "machine fake_sqrt(x: f64) -> f64 { x }\n",
            "",
            &sqrt_x,
            "fake_sqrt(x)",
            "4.0",
        ),
    ];

    for (case_name, helper_source, requires_clause, ensures_clause, body_expr, argument) in cases {
        let main_source = format!(
            "{FLOAT_MEANING_IMPORTS}{helper_source}\
             machine bad(x: f64) -> f64 {requires_clause} ensures {ensures_clause} {{ {body_expr} }}\n\
             machine entry_start() {{ let _value: f64 = bad({argument}); }}\n"
        );
        let (accepted, stderr) = project::check(
            &format!("float_meaning_neg_{case_name}"),
            &[("build.omg", &build_source), ("main.omg", &main_source)],
            &["--check", "build.omg"],
        );
        assert!(
            !accepted,
            "negative case `{case_name}` unexpectedly passed check:\n{stderr}"
        );
        assert!(
            stderr.contains("cannot prove") && !stderr.contains("no visible declaration"),
            "negative case `{case_name}` failed for an unexpected reason:\n{stderr}"
        );
    }
}

#[test]
fn scalar_smoother_and_branchless_clamp_agree_between_native_and_psi_with_all_optimizations() {
    let mut enabled_optimizations = vec!["UnsignedPowerOfTwoRemainderMask"];
    if cfg!(target_arch = "x86_64") {
        enabled_optimizations.extend(["X86ScaledIndexedLoad", "X86RelaxConditionalBranchesToRel8"]);
    }
    enabled_optimizations.extend([
        "SelectedAcyclicCallInlining",
        "SelectedPackedVectorPromotion",
    ]);
    let build_source = float_application_manifest(
        "scalar_smoother_clamp_gate",
        &enabled_optimizations,
        "    builder.x86_deployment_features = X86DeploymentFeatures::AvxFma3;\n",
    );
    assert_native_and_psi_agree(
        "scalar_smoother_branchless_clamp_gate",
        &build_source,
        r#"use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/process/process_exit_native.omg;

machine smooth_step(x: f32, target: f32, alpha: f32) -> f32 terminates? {
    let lo: f32 = -1.0f32;
    let hi: f32 = 3.0f32;
    let c1: f32 = match target < lo { true -> lo, _ -> target };
    let c2: f32 = match hi < c1 { true -> hi, _ -> c1 };
    let next: f32 = x + (c2 - x) * alpha;
    transition { _ -> (next) }
}

machine run_loop(x: f32, alpha: f32, acc: f32, i: u64) -> u32 terminates? {
    transition i < 64u64 {
        true -> step(x, alpha, acc, i),
        _ -> done(acc)
    }
    machine step(x: f32, alpha: f32, acc: f32, i: u64) -> u32 terminates?
    requires i < 64u64
    {
        let target: f32 = match (i & 1u64) == 0u64 { true -> 5.0f32, _ -> -2.0f32 };
        let nx: f32 = smooth_step(x, target, alpha);
        let nacc: f32 = acc + nx;
        transition { _ -> run_loop(nx, alpha, nacc, i + 1u64) }
    }
    machine done(acc: f32) -> u32 terminates? {
        // After 64 steps alternating clamped targets +3.0 and -1.0 with alpha=0.25,
        // acc is well above 30.0 and below 80.0.
        transition acc > 30.0f32 && acc < 80.0f32 {
            true -> (0u32),
            _ -> (1u32)
        }
    }
}

machine entry_start() reaches |process_exit|::ProcessExit terminates? {
    let rc: u32 = run_loop(0.25f32, 0.25f32, 0.0f32, 0u64);
    transition rc == 0u32 {
        true -> pass(),
        _ -> fail()
    }
    machine pass() { |process_exit_native|::ProcessExitPrimitive(0); }
    machine fail() { |process_exit_native|::ProcessExitPrimitive(1); }
}
"#,
        &["--every-validator"],
        false,
    );
}
