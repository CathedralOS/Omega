// We test numeric policy domains and operators across Psi and native execution,
// including shift pairs, record invariants, local-domain shadowing, arbitrary-width
// carriers, and refusal of bare or mismatched policies.

#[path = "../../support/declared_exit.rs"]
mod declared_exit;
use declared_exit::project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::PathBuf;

const NUMERIC_POLICY_IMPORT: &str = "use {omega}/language/core/numeric/numeric_policy.omg;\n";

fn policy_fixture(tier: &str) -> PathBuf {
    project::fixture_directory(&format!("numeric/{tier}/policy_operators"))
}

fn assert_source_checked_refused(case_label: &str, source: &str, expected_fragments: &[&str]) {
    let (_scratch_directory, output, report) = project::stage_and_run(
        "policy-operators-source",
        &[("main.omg", source)],
        &["--check", "main.omg"],
    );
    project::assert_output_refused(&output, expected_fragments, case_label);
    assert!(
        !report.contains("internal compiler error"),
        "{case_label} hit internal compiler error: {report}"
    );
}

fn assert_source_silent_return(source: &str) {
    let scratch_directory = project::stage("policy-operators-run", &[("main.omg", source)]);
    let interpreted = project::omega(scratch_directory.path(), &["run", "main.omg"]);
    project::assert_output_succeeds(&interpreted, "Psi run failed");
    assert!(
        interpreted.stdout.is_empty() && interpreted.stderr.is_empty(),
        "unexpected Psi output: {interpreted:?}"
    );
    let built = project::build_and_run(scratch_directory.path(), &["main.omg"]);
    assert_eq!(
        built.status.code(),
        Some(0),
        "native execution failed: {built:?}"
    );
    assert_eq!(interpreted.stdout, built.stdout);
    assert_eq!(interpreted.stderr, built.stderr);
}

#[test]
fn every_shift_policy_pair_and_total_bitwise_operation_runs_when_interpreted_and_built() {
    declared_exit::assert_declared_exit(&policy_fixture("run"), "main.omg");
}

#[test]
fn a_wrapping_count_cannot_relax_an_exact_shift_requirement() {
    let fixture_directory = policy_fixture("fail");
    let expected = std::fs::read_to_string(fixture_directory.join("expected.txt")).unwrap();
    let scratch_directory = TemporaryDirectory::create("policy-operators", false).unwrap();
    for file_name in ["main.omg", "build.omg"] {
        std::fs::copy(
            fixture_directory.join(file_name),
            scratch_directory.path().join(file_name),
        )
        .unwrap();
    }
    project::assert_omega_refused(
        scratch_directory.path(),
        &["--check", "main.omg"],
        &[expected.trim()],
    );
}

#[test]
fn boolean_casts_select_zero_or_one_after_evaluating_the_operand_once() {
    let fixture_directory = project::fixture_directory("numeric/run/boolean_integer_cast");
    declared_exit::assert_declared_exit(&fixture_directory, "main.omg");
}

#[test]
fn a_named_exact_shift_checks_its_declared_count_before_removing_the_policy() {
    const SOURCE: &str = r"
use {omega}/language/core/numeric/numeric_policy.omg;
machine value() -> u8 {
    |numeric_policy|::Wrapping::shl_plain_left_wrapping::<u8, u8>(
        4u8, 1u8 as + |numeric_policy|::Wrapping)
}
machine main() crashes? Trap {
    match value() == 8u8 { true -> done(), false -> wrong() };
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
";
    assert_source_silent_return(SOURCE);
    for (count_expression, expected_actual) in [
        ("1u8", "carries no domain"),
        ("1u8 as + |numeric_policy|::Trapping", "carries `Trapping`"),
    ] {
        let invalid_source =
            SOURCE.replace("1u8 as + |numeric_policy|::Wrapping", count_expression);
        assert_source_checked_refused(
            count_expression,
            &invalid_source,
            &[
                expected_actual,
                "parameter it is passed for declares `Wrapping`",
            ],
        );
    }
}

#[test]
fn a_record_invariant_uses_the_arithmetic_policy_of_its_fields() {
    const SOURCE: &str = r"
use {omega}/language/core/numeric/numeric_policy.omg;
data Pair [copy] requires embed(left + right) == 0 {
    left: u8 in |numeric_policy|::Wrapping;
    right: u8 in |numeric_policy|::Wrapping;
}
machine main() {
    let pair: Pair = Pair {
        left: 255u8 as + |numeric_policy|::Wrapping,
        right: 1u8 as + |numeric_policy|::Wrapping
    };
}
";
    project::stage_and_assert_omega_succeeds(
        "policy-operators-record-invariant",
        &[("main.omg", SOURCE)],
        &["--check", "main.omg"],
    );
    assert_source_checked_refused(
        "record_invariant_mismatch",
        &SOURCE.replace("255u8", "254u8"),
        &["cannot prove requires clause 1 of a data type"],
    );
}

#[test]
fn imported_core_policy_domains_run_arithmetic_and_comparisons_on_psi_and_native() {
    assert_source_silent_return(
        r"
use {omega}/language/core/numeric/numeric_policy.omg;

machine main() crashes? Trap {
    let wa: u8 in |numeric_policy|::Wrapping = 250u8 as + |numeric_policy|::Wrapping;
    let wb: u8 in |numeric_policy|::Wrapping = 10u8 as + |numeric_policy|::Wrapping;
    let w_add_both: u8 in |numeric_policy|::Wrapping = wa + wb;
    let w_add_right: u8 in |numeric_policy|::Wrapping = wa + 10u8;
    let w_add_left: u8 in |numeric_policy|::Wrapping = 10u8 + wa;
    let w_sub: u8 in |numeric_policy|::Wrapping = wb - wa;
    let w_mul: u8 in |numeric_policy|::Wrapping = (20u8 as + |numeric_policy|::Wrapping) * 20u8;
    let w_min: i8 in |numeric_policy|::Wrapping = (-128i8) as + |numeric_policy|::Wrapping;
    let w_div_min: i8 in |numeric_policy|::Wrapping = w_min / (-1i8);
    let w_rem_min: i8 in |numeric_policy|::Wrapping = w_min % (-1i8);

    let sa: u8 in |numeric_policy|::Saturating = 250u8 as + |numeric_policy|::Saturating;
    let sb: u8 in |numeric_policy|::Saturating = 10u8 as + |numeric_policy|::Saturating;
    let s_add_both: u8 in |numeric_policy|::Saturating = sa + sb;
    let s_add_right: u8 in |numeric_policy|::Saturating = sa + 10u8;
    let s_add_left: u8 in |numeric_policy|::Saturating = 10u8 + sa;
    let s_sub: u8 in |numeric_policy|::Saturating = sb - sa;
    let s_mul: u8 in |numeric_policy|::Saturating = (20u8 as + |numeric_policy|::Saturating) * 20u8;
    let s_min: i8 in |numeric_policy|::Saturating = (-128i8) as + |numeric_policy|::Saturating;
    let s_div_min: i8 in |numeric_policy|::Saturating = s_min / (-1i8);
    let s_rem_min: i8 in |numeric_policy|::Saturating = s_min % (-1i8);

    let ta: u32 in |numeric_policy|::Trapping = 100u32 as + |numeric_policy|::Trapping;
    let tb: u32 in |numeric_policy|::Trapping = 25u32 as + |numeric_policy|::Trapping;
    let t_add_both: u32 in |numeric_policy|::Trapping = ta + tb;
    let t_add_right: u32 in |numeric_policy|::Trapping = ta + 25u32;
    let t_add_left: u32 in |numeric_policy|::Trapping = 25u32 + ta;
    let t_sub: u32 in |numeric_policy|::Trapping = ta - tb;
    let t_mul: u32 in |numeric_policy|::Trapping = ta * 3u32;
    let t_div: u32 in |numeric_policy|::Trapping = ta / tb;
    let t_rem: u32 in |numeric_policy|::Trapping = ta % 30u32;

    let ok: bool8 =
        w_add_both == 4u8
        && 4u8 == w_add_right
        && w_add_both == w_add_left
        && w_sub == 16u8
        && w_mul == 144u8
        && w_div_min == (-128i8)
        && w_rem_min == 0i8
        && s_add_both == 255u8
        && 255u8 == s_add_right
        && s_add_both == s_add_left
        && s_sub == 0u8
        && s_mul == 255u8
        && s_div_min == 127i8
        && s_rem_min == 0i8
        && t_add_both == 125u32
        && 125u32 == t_add_right
        && t_add_both == t_add_left
        && t_sub == 75u32
        && t_mul == 300u32
        && t_div == 4u32
        && t_rem == 10u32
        && wa > wb
        && wb < wa
        && wa != wb
        && sa >= 250u8
        && 10u8 <= sb
        && ta > 25u32
        && 25u32 < ta;
    transition ok {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
",
    );
}

#[test]
fn imported_core_policy_domain_and_same_named_local_domain_select_their_own_operators() {
    assert_source_silent_return(
        r"
use {omega}/language/core/numeric/numeric_policy.omg;

domain u32::Wrapping;

machine + Wrapping::add_local(left: u32 in Wrapping, right: u32 in Wrapping) -> u32 in Wrapping {
    (((left as -Wrapping) +% (right as -Wrapping)) +% 100u32) as +Wrapping
}

machine main() crashes? Trap {
    let core_a: u32 in |numeric_policy|::Wrapping = 4294967295u32 as + |numeric_policy|::Wrapping;
    let core_b: u32 in |numeric_policy|::Wrapping = 2u32 as + |numeric_policy|::Wrapping;
    let core_sum: u32 in |numeric_policy|::Wrapping = core_a + core_b;

    let local_a: u32 in Wrapping = 10u32 as +Wrapping;
    let local_b: u32 in Wrapping = 20u32 as +Wrapping;
    let local_sum: u32 in Wrapping = local_a + local_b;

    let core_raw: u32 = core_sum as - |numeric_policy|::Wrapping;
    let local_raw: u32 = local_sum as -Wrapping;
    transition core_raw == 1u32 && local_raw == 130u32 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
",
    );

    // Mixing the imported core domain with a same-named local domain, or using a
    // same-named local domain with no `+` declaration, must both be refused.
    for (case_label, body) in [
        (
            "mixed_core_and_local_wrapping",
            "domain u32::Wrapping;\n\
             machine + Wrapping::add_local(left: u32 in Wrapping, right: u32 in Wrapping) -> u32 in Wrapping {\n\
                 (((left as -Wrapping) +% (right as -Wrapping)) +% 100u32) as +Wrapping\n\
             }\n\
             machine mixed(core_value: u32 in |numeric_policy|::Wrapping, local_value: u32 in Wrapping) -> u32 in Wrapping {\n\
                 core_value + local_value\n\
             }\n",
        ),
        (
            "local_saturating_without_add",
            "domain u32::Saturating;\n\
             machine add_local(left: u32 in Saturating, right: u32 in Saturating) -> u32 in Saturating { left + right }\n",
        ),
    ] {
        assert_source_checked_refused(
            case_label,
            &format!("{NUMERIC_POLICY_IMPORT}{body}"),
            &["with no declared `+`"],
        );
    }
}

#[test]
fn invalid_imported_core_policy_uses_are_refused() {
    // Mixing two distinct imported core policies has no declared `+`.
    assert_source_checked_refused(
        "mixed_wrapping_and_saturating",
        &format!(
            "{NUMERIC_POLICY_IMPORT}\
             machine mixed(left: u32 in |numeric_policy|::Wrapping, right: u32 in |numeric_policy|::Saturating) -> u32 in |numeric_policy|::Wrapping {{ left + right }}\n"
        ),
        &["with no declared `+`"],
    );

    // Non-fixed-width carriers reject as ineligible domain applications.
    for carrier_type in ["bool8", "f64", "u"] {
        assert_source_checked_refused(
            carrier_type,
            &format!(
                "{NUMERIC_POLICY_IMPORT}\
                 machine bad(value: {carrier_type} in |numeric_policy|::Wrapping) -> {carrier_type} in |numeric_policy|::Wrapping {{ value }}\n"
            ),
            &["an ineligible carrier application is rejected"],
        );
    }

    // Imported Wrapping and Saturating division still enforce a nonzero divisor.
    for domain_name in ["Wrapping", "Saturating"] {
        assert_source_checked_refused(
            domain_name,
            &format!(
                "{NUMERIC_POLICY_IMPORT}\
                 machine divide_by_zero(value: u32 in |numeric_policy|::{domain_name}) -> u32 in |numeric_policy|::{domain_name} {{ value / 0u32 }}\n"
            ),
            &[],
        );
    }
}

#[test]
fn bare_policy_names_without_declaration_are_refused() {
    for domain_name in ["Wrapping", "Saturating", "Trapping"] {
        for (case_label, source) in [
            (
                format!("bare_type_{domain_name}"),
                format!(
                    "machine bad(value: u32 in {domain_name}) -> u32 in {domain_name} {{ value }}\n"
                ),
            ),
            (
                format!("bare_cast_{domain_name}"),
                format!("machine bad() -> u32 {{ (1u32 as +{domain_name}) as -{domain_name} }}\n"),
            ),
            // Even when numeric_policy is imported, a bare policy spelling without
            // its file qualifier (`|numeric_policy|::...`) has no declaration in scope.
            (
                format!("imported_but_bare_{domain_name}"),
                format!(
                    "{NUMERIC_POLICY_IMPORT}\
                     machine bad(value: u32 in {domain_name}) -> u32 in {domain_name} {{ value }}\n"
                ),
            ),
        ] {
            assert_source_checked_refused(&case_label, &source, &[]);
        }
    }
}

#[test]
fn arbitrary_width_core_policy_operations_agree_on_psi_and_native_and_refuse_zero_divisors() {
    assert_source_silent_return(
        r"
use {omega}/language/core/numeric/numeric_policy.omg;

machine main() crashes? Trap {
    let wu_a: u13 in |numeric_policy|::Wrapping = 8190u13 as + |numeric_policy|::Wrapping;
    let wu_b: u13 in |numeric_policy|::Wrapping = 5u13 as + |numeric_policy|::Wrapping;
    let wu_add: u13 in |numeric_policy|::Wrapping = wu_a + wu_b;
    let wu_sub: u13 in |numeric_policy|::Wrapping = wu_b - wu_a;
    let wu_mul: u13 in |numeric_policy|::Wrapping = (100u13 as + |numeric_policy|::Wrapping) * 100u13;
    let wu_shl_mod: u13 in |numeric_policy|::Wrapping = (1u13 as + |numeric_policy|::Wrapping) << 14u8;
    let wu_shl_anon: u13 in |numeric_policy|::Wrapping = (1u13 as + |numeric_policy|::Wrapping) << 2;
    let wu_and: u13 in |numeric_policy|::Wrapping = (0x1F0Fu13 as + |numeric_policy|::Wrapping) & 0x0FF0u13;
    let wu_not: u13 in |numeric_policy|::Wrapping = ~(0u13 as + |numeric_policy|::Wrapping);

    let wi_min: i13 in |numeric_policy|::Wrapping = (-4096i13) as + |numeric_policy|::Wrapping;
    let wi_div_min: i13 in |numeric_policy|::Wrapping = wi_min / (-1i13);
    let wi_rem_min: i13 in |numeric_policy|::Wrapping = wi_min % (-1i13);
    let wi_shr: i13 in |numeric_policy|::Wrapping = ((-16i13) as + |numeric_policy|::Wrapping) >> 2;

    let su_add: u13 in |numeric_policy|::Saturating = (8190u13 as + |numeric_policy|::Saturating) + 5u13;
    let si_min: i13 in |numeric_policy|::Saturating = (-4096i13) as + |numeric_policy|::Saturating;
    let si_div_min: i13 in |numeric_policy|::Saturating = si_min / (-1i13);

    let ti_a: i13 in |numeric_policy|::Trapping = 1000i13 as + |numeric_policy|::Trapping;
    let ti_sum: i13 in |numeric_policy|::Trapping = ti_a + 234i13;
    let ti_div: i13 in |numeric_policy|::Trapping = ti_a / 25i13;

    let ok: bool8 =
        wu_add == 3u13
        && wu_sub == 7u13
        && wu_mul == 1808u13
        && wu_shl_mod == 2u13
        && wu_shl_anon == 4u13
        && wu_and == 0x0F00u13
        && wu_not == 8191u13
        && wi_div_min == (-4096i13)
        && wi_rem_min == 0i13
        && wi_shr == (-4i13)
        && su_add == 8191u13
        && si_div_min == 4095i13
        && ti_sum == 1234i13
        && ti_div == 40i13
        && wu_a > wu_b
        && wi_min < 0i13;
    transition ok {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
",
    );

    // Negative twin: generic Wrapping and Saturating division still refuse a zero divisor on i13.
    for domain_name in ["Wrapping", "Saturating"] {
        assert_source_checked_refused(
            &format!("i13_{domain_name}_div_zero"),
            &format!(
                "{NUMERIC_POLICY_IMPORT}\
                 machine divide_by_zero_i13(value: i13 in |numeric_policy|::{domain_name}) -> i13 in |numeric_policy|::{domain_name} {{ value / 0i13 }}\n"
            ),
            &[],
        );
    }
}

#[test]
fn policy_domain_destinations_require_explicit_casts_without_internal_errors() {
    // Positive twin: explicit casts match plain and policy-qualified destinations.
    project::stage_and_assert_omega_succeeds(
        "policy-domain-explicit-casts",
        &[(
            "main.omg",
            &format!(
                "{NUMERIC_POLICY_IMPORT}\
                 machine accept(value: i32 in |numeric_policy|::Wrapping) -> i32 {{ value as - |numeric_policy|::Wrapping }}\n\
                 machine main() crashes? Trap {{\n\
                     let wrapped: i32 in |numeric_policy|::Wrapping = 0i32 as + |numeric_policy|::Wrapping;\n\
                     let plain: i32 = wrapped as - |numeric_policy|::Wrapping;\n\
                     let a: i32 = accept((0 - 1) as + |numeric_policy|::Wrapping);\n\
                     let b: i32 = accept((0i32 - 1i32) as + |numeric_policy|::Wrapping);\n\
                     transition plain == 0i32 && a == -1i32 && b == -1i32 {{ true -> done(), false -> bad() }}\n\
                     machine done() {{}}\n\
                     machine bad() crashes Trap {{ crash Trap; }}\n\
                 }}\n"
            ),
        )],
        &["--check", "main.omg"],
    );

    // Negative twins: literals, plain expressions, and policy-qualified values
    // must match destination domain sets exactly without reaching an internal error.
    let accept_machine = "machine accept(value: i32 in |numeric_policy|::Wrapping) -> i32 { value as - |numeric_policy|::Wrapping }\n";
    let cases = [
        (
            "qualified_literal_to_plain_local",
            "machine main() { let value: i32 = 0i32 as + |numeric_policy|::Wrapping; }\n",
            "carries `Wrapping`",
            "declares no domain",
        ),
        (
            "plain_suffixed_literal_to_policy_local",
            "machine main() { let value: i32 in |numeric_policy|::Wrapping = 0i32; }\n",
            "carries no domain",
            "declares `Wrapping`",
        ),
        (
            "plain_untyped_literal_to_policy_local",
            "machine main() { let value: i32 in |numeric_policy|::Wrapping = 0; }\n",
            "carries no domain",
            "declares `Wrapping`",
        ),
        (
            "plain_binary_expr_to_policy_parameter",
            &format!("{accept_machine}machine main() {{ let _x: i32 = accept(0 - 1); }}\n"),
            "carries no domain",
            "declares `Wrapping`",
        ),
        (
            "plain_suffixed_literal_to_policy_parameter",
            &format!("{accept_machine}machine main() {{ let _x: i32 = accept(0i32); }}\n"),
            "carries no domain",
            "declares `Wrapping`",
        ),
        (
            "policy_binary_expr_to_plain_return",
            "machine bad(a: u32) -> u32 { let aw: u32 in |numeric_policy|::Wrapping = a as + |numeric_policy|::Wrapping; aw + 1u32 }\n\
             machine main() { let _x: u32 = bad(1u32); }\n",
            "carries `Wrapping`",
            "declares no domain",
        ),
        (
            "mismatched_policy_local_binding",
            "machine main() {\n\
                 let a: i32 in |numeric_policy|::Wrapping = 0i32 as + |numeric_policy|::Wrapping;\n\
                 let b: i32 in |numeric_policy|::Saturating = a;\n\
             }\n",
            "carries `Wrapping`",
            "declares `Saturating`",
        ),
    ];
    for (case_label, body, expected_actual, expected_required) in cases {
        assert_source_checked_refused(
            case_label,
            &format!("{NUMERIC_POLICY_IMPORT}{body}"),
            &[expected_actual, expected_required],
        );
    }
}
