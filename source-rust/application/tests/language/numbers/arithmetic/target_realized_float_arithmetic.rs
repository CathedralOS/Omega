#[path = "../../../support/project.rs"]
mod project;

use project::{build_and_run_command, check, omega, stage};
use std::process::{Command, Stdio};

#[test]
fn checked_machine_multiply_then_add_agrees_between_native_and_psi_and_reports_admissions() {
    let project = stage(
        "target_realized_checked_float_positive",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "checked_float_multiply_then_add" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry_start);
}
"#,
            ),
            (
                "main.omg",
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
            ),
        ],
    );

    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .args(["build", "build.omg"])
        .current_dir(project.path())
        .stdin(Stdio::null());
    let built = build_and_run_command(&mut command);
    assert!(
        built.compiler.status.success(),
        "native build failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&built.compiler.stdout),
        String::from_utf8_lossy(&built.compiler.stderr),
    );
    let native = built
        .execution
        .expect("native executable must run when build succeeds");
    assert!(
        native.status.success(),
        "native executable failed with {:?}:\nstdout: {}\nstderr: {}",
        native.status.code(),
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr),
    );

    for expected in [
        "float-realization F32::multiply_then_add: checked-machine FloatSoftware::multiply_then_add_f32 (isa: baseline, controls: canonical-controls)",
        "float-realization F64::multiply_then_add: checked-machine FloatSoftware::multiply_then_add_f64 (isa: baseline, controls: canonical-controls)",
        "float-realization Float::multiply(f32): catalog-intrinsic (isa: baseline, controls: canonical-controls)",
        "float-realization Float::add(f32): catalog-intrinsic (isa: baseline, controls: canonical-controls)",
        "float-realization Float::multiply(f64): catalog-intrinsic (isa: baseline, controls: canonical-controls)",
        "float-realization Float::add(f64): catalog-intrinsic (isa: baseline, controls: canonical-controls)",
    ] {
        assert!(
            built.report.lines().any(|line| line == expected),
            "build report missing expected float realization `{expected}`:\n{}",
            built.report
        );
    }

    let psi = omega(project.path(), &["run", "build.omg"]);
    assert!(
        psi.status.success(),
        "Psi execution failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr),
    );
    assert_eq!(native.status.code(), psi.status.code());
    assert_eq!(native.stdout, psi.stdout);
}

#[test]
fn checked_machine_wrong_rounding_contract_is_refused() {
    let (ok, stderr) = check(
        "target_realized_checked_float_wrong_contract",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "wrong_float_contract" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry_start);
    builder.x86_deployment_features = X86DeploymentFeatures::AvxFma3;
}
"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/float/float_format.omg;
use {omega}/language/core/float/float_meaning.omg;
use {omega}/language/core/float/float_operations.omg;

// Fused multiply-add performs one rounding and must never prove the
// two-rounding FloatSemantics::multiply_then_add contract.
machine wrong_multiply_then_add(left: f64, right: f64, addend: f64) -> f64
reaches none

ensures
    |proof|::Identity::<|float_meaning|::FloatMeaning>(
        |float_operations|::Float::meaning64(result),
        |float_meaning|::FloatSemantics::multiply_then_add(
            |float_format|::FloatFormat::BINARY64,
            |float_operations|::Float::meaning64(left),
            |float_operations|::Float::meaning64(right),
            |float_operations|::Float::meaning64(addend)
        )
    )
{
    |float_operations|::F64::fused_multiply_add(left, right, addend)
}

machine entry_start() {
    let _value: f64 = wrong_multiply_then_add(1.5, 2.0, 3.0);
}
"#,
            ),
        ],
        &["check", "build.omg"],
    );
    assert!(
        !ok,
        "wrong rounding contract unexpectedly compiled:\n{stderr}"
    );
}

#[test]
fn unsupported_canonical_float_operation_names_operation_and_target_constraint() {
    let (ok, stderr) = check(
        "target_realized_unsupported_float",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "unsupported_float" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry_start);
}
"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/float/float_operations.omg;

machine entry_start() {
    let _value: f64 = |float_operations|::F64::fused_multiply_add_toward_zero(1.5, 2.0, 3.0);
}
"#,
            ),
        ],
        &["build", "--target", "linux_x86_64", "build.omg"],
    );
    assert!(
        !ok,
        "unsupported canonical float operation unexpectedly compiled"
    );
    assert!(
        stderr.contains("F64::fused_multiply_add_toward_zero"),
        "diagnostic should name the canonical float operation:\n{stderr}"
    );
    assert!(
        stderr.contains("linux_x86_64"),
        "diagnostic should name the target:\n{stderr}"
    );
    assert!(
        stderr.contains("no realization on target"),
        "diagnostic should name the target realization constraint:\n{stderr}"
    );
}

#[test]
fn float_meaning_clauses_derive_from_helper_bodies_including_abs_f64_and_sqrt_f64() {
    let project = stage(
        "float_meaning_helper_body_positive",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "float_meaning_helpers" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry_start);
}
"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/float/float_format.omg;
use {omega}/language/core/float/float_meaning.omg;
use {omega}/language/core/float/float_operations.omg;
use {omega}/language/core/math/math.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/process/process_exit_native.omg;

// Helpers prove their `Identity<FloatMeaning>` postconditions from their
// bodies, and callers compose those contracts across calls.
machine own_sqrt(x: f64) -> f64
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::FloatSemantics::square_root(
        |float_format|::FloatFormat::BINARY64,
        |float_operations|::F64::meaning(x)
    )
)
{
    |math|::sqrt_f64(x)
}

machine own_abs(x: f64) -> f64
ensures
    (x == 0.0 && |proof|::Identity::<|float_meaning|::FloatMeaning>(
        |float_operations|::F64::meaning(result),
        |float_operations|::F64::meaning(0.0)
    )) ||
    (x < 0.0 && |proof|::Identity::<|float_meaning|::FloatMeaning>(
        |float_operations|::F64::meaning(result),
        |float_operations|::FloatSemantics::negate(
            |float_format|::FloatFormat::BINARY64,
            |float_operations|::F64::meaning(x)
        )
    )) ||
    (x != 0.0 && !(x < 0.0) && |proof|::Identity::<|float_meaning|::FloatMeaning>(
        |float_operations|::F64::meaning(result),
        |float_operations|::F64::meaning(x)
    ))
{
    |math|::abs_f64(x)
}

machine my_abs(value: f64) -> f64
ensures
    (value == 0.0 && |proof|::Identity::<|float_meaning|::FloatMeaning>(
        |float_operations|::F64::meaning(result),
        |float_operations|::F64::meaning(0.0)
    )) ||
    (value < 0.0 && |proof|::Identity::<|float_meaning|::FloatMeaning>(
        |float_operations|::F64::meaning(result),
        |float_operations|::FloatSemantics::negate(
            |float_format|::FloatFormat::BINARY64,
            |float_operations|::F64::meaning(value)
        )
    )) ||
    (value != 0.0 && !(value < 0.0) && |proof|::Identity::<|float_meaning|::FloatMeaning>(
        |float_operations|::F64::meaning(result),
        |float_operations|::F64::meaning(value)
    ))
{
    transition {
        value == 0.0 -> (0.0),
        value < 0.0 -> (|float_operations|::F64::negate(value)),
        _ -> (value)
    }
}

machine hypot(a: f64, b: f64) -> f64
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::FloatSemantics::square_root(
        |float_format|::FloatFormat::BINARY64,
        |float_operations|::FloatSemantics::add(
            |float_format|::FloatFormat::BINARY64,
            |float_operations|::FloatSemantics::multiply(
                |float_format|::FloatFormat::BINARY64,
                |float_operations|::F64::meaning(a),
                |float_operations|::F64::meaning(a)
            ),
            |float_operations|::FloatSemantics::multiply(
                |float_format|::FloatFormat::BINARY64,
                |float_operations|::F64::meaning(b),
                |float_operations|::F64::meaning(b)
            )
        )
    )
)
{
    let aa: f64 = a * a;
    let bb: f64 = b * b;
    let sum: f64 = aa + bb;
    |math|::sqrt_f64(sum)
}

machine check_own_sqrt(x: f64) -> f64
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::FloatSemantics::square_root(
        |float_format|::FloatFormat::BINARY64,
        |float_operations|::F64::meaning(x)
    )
)
{
    own_sqrt(x)
}

machine check_abs_neg(x: f64) -> f64
requires x < 0.0
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::FloatSemantics::negate(
        |float_format|::FloatFormat::BINARY64,
        |float_operations|::F64::meaning(x)
    )
)
{
    |math|::abs_f64(x)
}

machine check_abs_zero(x: f64) -> f64
requires x == 0.0
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::F64::meaning(0.0)
)
{
    own_abs(x)
}

machine check_abs_pos(x: f64) -> f64
requires x > 0.0
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::F64::meaning(x)
)
{
    own_abs(x)
}

machine check_my_abs_neg(x: f64) -> f64
requires x < 0.0
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::FloatSemantics::negate(
        |float_format|::FloatFormat::BINARY64,
        |float_operations|::F64::meaning(x)
    )
)
{
    my_abs(x)
}

machine check_my_abs_zero(x: f64) -> f64
requires x == 0.0
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::F64::meaning(0.0)
)
{
    my_abs(x)
}

machine check_my_abs_pos(x: f64) -> f64
requires x > 0.0
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::F64::meaning(x)
)
{
    my_abs(x)
}

machine check_hypot(a: f64, b: f64) -> f64
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::FloatSemantics::square_root(
        |float_format|::FloatFormat::BINARY64,
        |float_operations|::FloatSemantics::add(
            |float_format|::FloatFormat::BINARY64,
            |float_operations|::FloatSemantics::multiply(
                |float_format|::FloatFormat::BINARY64,
                |float_operations|::F64::meaning(a),
                |float_operations|::F64::meaning(a)
            ),
            |float_operations|::FloatSemantics::multiply(
                |float_format|::FloatFormat::BINARY64,
                |float_operations|::F64::meaning(b),
                |float_operations|::F64::meaning(b)
            )
        )
    )
)
{
    hypot(a, b)
}

machine entry_start() reaches |process_exit|::ProcessExit {
    let s: f64 = check_own_sqrt(9.0);
    let a_neg: f64 = check_abs_neg(-4.0);
    let a_zero: f64 = check_abs_zero(-0.0);
    let a_pos: f64 = check_abs_pos(5.0);
    let m_neg: f64 = check_my_abs_neg(-7.0);
    let m_zero: f64 = check_my_abs_zero(-0.0);
    let m_pos: f64 = check_my_abs_pos(8.0);
    let h: f64 = check_hypot(3.0, 4.0);

    transition s == 3.0 && a_neg == 4.0 && a_zero == 0.0 && a_pos == 5.0
        && m_neg == 7.0 && m_zero == 0.0 && m_pos == 8.0 && h == 5.0
    {
        true -> pass(),
        false -> fail()
    }
    machine pass() { |process_exit_native|::ProcessExitPrimitive(0); }
    machine fail() { |process_exit_native|::ProcessExitPrimitive(1); }
}
"#,
            ),
        ],
    );

    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .args(["build", "build.omg"])
        .current_dir(project.path())
        .stdin(Stdio::null());
    let built = build_and_run_command(&mut command);
    assert!(
        built.compiler.status.success(),
        "native build failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&built.compiler.stdout),
        String::from_utf8_lossy(&built.compiler.stderr),
    );
    let native = built
        .execution
        .expect("native executable must run when build succeeds");
    assert!(
        native.status.success(),
        "native executable failed with {:?}:\nstdout: {}\nstderr: {}",
        native.status.code(),
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr),
    );

    let psi = omega(project.path(), &["run", "build.omg"]);
    assert!(
        psi.status.success(),
        "Psi execution failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr),
    );
    assert_eq!(native.status.code(), psi.status.code());
    assert_eq!(native.stdout, psi.stdout);
}

#[test]
fn false_float_meaning_clauses_on_abs_f64_sqrt_f64_and_helpers_are_rejected() {
    let build_omg = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "bad_float_meaning" };
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry_start);
}
"#;
    let header = r#"use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/float/float_format.omg;
use {omega}/language/core/float/float_meaning.omg;
use {omega}/language/core/float/float_operations.omg;
use {omega}/language/core/math/math.omg;
"#;

    let cases: &[(&str, &str)] = &[
        (
            "abs_without_guard",
            r#"
machine bad(x: f64) -> f64
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::F64::meaning(x)
)
{ |math|::abs_f64(x) }
machine entry_start() { let _v: f64 = bad(-1.0); }
"#,
        ),
        (
            "abs_wrong_sign_when_positive",
            r#"
machine bad(x: f64) -> f64
requires x > 0.0
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::FloatSemantics::negate(
        |float_format|::FloatFormat::BINARY64,
        |float_operations|::F64::meaning(x)
    )
)
{ |math|::abs_f64(x) }
machine entry_start() { let _v: f64 = bad(2.0); }
"#,
        ),
        (
            "abs_nonneg_signed_zero_not_identity",
            r#"
machine bad(x: f64) -> f64
requires x >= 0.0
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::F64::meaning(x)
)
{ |math|::abs_f64(x) }
machine entry_start() { let _v: f64 = bad(-0.0); }
"#,
        ),
        (
            "own_sqrt_claiming_raw_input",
            r#"
machine own_sqrt(x: f64) -> f64 { |math|::sqrt_f64(x) }
machine bad(x: f64) -> f64
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::F64::meaning(x)
)
{ own_sqrt(x) }
machine entry_start() { let _v: f64 = bad(4.0); }
"#,
        ),
        (
            "my_abs_zero_not_negate_of_pos_zero",
            r#"
machine my_abs(value: f64) -> f64 {
    transition {
        value == 0.0 -> (0.0),
        value < 0.0 -> (|float_operations|::F64::negate(value)),
        _ -> (value)
    }
}
machine bad(x: f64) -> f64
requires x == 0.0
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::FloatSemantics::negate(
        |float_format|::FloatFormat::BINARY64,
        |float_operations|::F64::meaning(x)
    )
)
{ my_abs(x) }
machine entry_start() { let _v: f64 = bad(0.0); }
"#,
        ),
        (
            "fake_sqrt_helper_body_rejected",
            r#"
machine fake_sqrt(x: f64) -> f64 { x }
machine bad(x: f64) -> f64
ensures |proof|::Identity::<|float_meaning|::FloatMeaning>(
    |float_operations|::F64::meaning(result),
    |float_operations|::FloatSemantics::square_root(
        |float_format|::FloatFormat::BINARY64,
        |float_operations|::F64::meaning(x)
    )
)
{ fake_sqrt(x) }
machine entry_start() { let _v: f64 = bad(4.0); }
"#,
        ),
    ];

    for (name, body) in cases {
        let main_omg = format!("{header}{body}");
        let (ok, stderr) = check(
            &format!("float_meaning_neg_{name}"),
            &[("build.omg", build_omg), ("main.omg", &main_omg)],
            &["--check", "build.omg"],
        );
        assert!(
            !ok,
            "negative case `{name}` unexpectedly passed check:\n{stderr}"
        );
        assert!(
            stderr.contains("cannot prove") && !stderr.contains("no visible declaration"),
            "negative case `{name}` failed for an unexpected reason:\n{stderr}"
        );
    }
}

#[test]
fn scalar_smoother_and_branchless_clamp_agree_between_native_and_psi_with_all_optimizations() {
    let x86_optimizations = if cfg!(target_arch = "x86_64") {
        "    Optimizations::enable(@mutable builder.optimizations, Optimization::X86ScaledIndexedLoad);\n    Optimizations::enable(@mutable builder.optimizations, Optimization::X86RelaxConditionalBranchesToRel8);\n"
    } else {
        ""
    };
    let build_omg = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "scalar_smoother_clamp_gate" }};
    builder.x86_deployment_features = X86DeploymentFeatures::AvxFma3;
    Optimizations::enable(@mutable builder.optimizations, Optimization::UnsignedPowerOfTwoRemainderMask);
{x86_optimizations}    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::entry_start);
}}
"#
    );
    let project = stage(
        "scalar_smoother_branchless_clamp_gate",
        &[
            ("build.omg", build_omg.as_str()),
            (
                "main.omg",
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
            ),
        ],
    );

    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .args(["--every-validator", "build.omg"])
        .current_dir(project.path())
        .stdin(Stdio::null());
    let built = build_and_run_command(&mut command);
    assert!(
        built.compiler.status.success(),
        "native build with --every-validator failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&built.compiler.stdout),
        String::from_utf8_lossy(&built.compiler.stderr),
    );
    let native = built
        .execution
        .expect("native executable must run when build succeeds");
    assert!(
        native.status.success(),
        "native executable failed with {:?}:\nstdout: {}\nstderr: {}",
        native.status.code(),
        String::from_utf8_lossy(&native.stdout),
        String::from_utf8_lossy(&native.stderr),
    );

    let psi = omega(project.path(), &["run", "build.omg"]);
    assert!(
        psi.status.success(),
        "Psi execution failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&psi.stdout),
        String::from_utf8_lossy(&psi.stderr),
    );
    assert_eq!(native.status.code(), psi.status.code());
}

#[test]
fn packed_feature_admission_matches_the_build_deployment() {
    let template = include_str!("../../../fixtures/packed_feature_admission/build.omg");
    for (source, mnemonic, feature) in [
        (
            include_str!("../../../fixtures/packed_feature_admission/fma.omg"),
            "vfmaddps",
            "fma3",
        ),
        (
            include_str!("../../../fixtures/packed_feature_admission/extract.omg"),
            "vextracti128_low_u8x32",
            "avx2",
        ),
    ] {
        for (profile, target, accepts) in [
            ("Baseline", "linux_x86_64", false),
            ("AvxFma3", "linux_x86_64", feature == "fma3"),
            ("Baseline", "linux_arm64", true),
        ] {
            let build = template
                .replace("::Baseline", &format!("::{profile}"))
                .replace("linux_x86_64", target);
            let project = stage(
                "packed_feature",
                &[("build.omg", &build), ("main.omg", source)],
            );
            for command in ["--check", "build"] {
                let result = omega(project.path(), &[command, "--target", target, "build.omg"]);
                let stderr = String::from_utf8_lossy(&result.stderr);
                assert_eq!(
                    result.status.success(),
                    accepts,
                    "{command} {mnemonic} {profile} {target}: {stderr}"
                );
                if !accepts {
                    assert!(
                        stderr.contains(mnemonic) && stderr.contains(feature),
                        "{stderr}"
                    );
                }
            }
        }
    }
}
