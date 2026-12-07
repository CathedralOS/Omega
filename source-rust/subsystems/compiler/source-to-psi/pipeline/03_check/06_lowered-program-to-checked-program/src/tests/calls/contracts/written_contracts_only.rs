//! Every machine—including private helpers and nested states—checks strictly
//! against its written contract: no precondition inference from callers, no
//! body-derived return summaries, and no crash-route narrowing across calls.

use crate::RouteVerdict;
use crate::tests::build_purpose::judge_build;
use terminal_check_tables::obligations::ObligationKind;

#[test]
fn omitted_requires_on_a_private_helper_does_not_infer_caller_preconditions() {
    let source = r#"
machine helper(value: u32) -> u32 { value - 1 }
machine build_entry() -> u32 { helper(1) }
"#;
    let verdict = judge_build(source).unwrap();
    assert!(
        matches!(
            &verdict,
            RouteVerdict::Rejected { unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. }))
        ),
        "omitted requires on private helper must reject unproved subtraction: {verdict:?}"
    );

    let explicit = source.replace(
        "machine helper(value: u32) -> u32 {",
        "machine helper(value: u32) -> u32 requires value >= 1 {",
    );
    let accepted = judge_build(&explicit).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "explicit requires on private helper must accept: {accepted:?}"
    );
}

#[test]
fn private_helper_body_does_not_leak_unwritten_return_bounds_to_callers() {
    let source = r#"
machine produce() -> u32 ensures result <= 10 { 5 }
machine build_entry() -> u32 { 5 - produce() }
"#;
    let verdict = judge_build(source).unwrap();
    assert!(
        matches!(
            &verdict,
            RouteVerdict::Rejected { unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::OperationSafety { .. }))
        ),
        "caller must see only written `ensures result <= 10`, not body literal 5: {verdict:?}"
    );

    let explicit = source.replace("ensures result <= 10", "ensures result <= 5");
    let accepted = judge_build(&explicit).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "explicit `ensures result <= 5` must accept: {accepted:?}"
    );
}

#[test]
fn private_helper_crash_ceiling_does_not_narrow_for_callers() {
    let source = r#"
machine fail() -> u32 crashes Trap { crash Trap; }
machine maybe_fail(x: u32) -> u32
crashes? Trap
{
    transition x == 0 {
        true -> fail(),
        false -> x
    }
}
machine build_entry(x: u32) -> u32
requires x > 0
{
    maybe_fail(x)
}
"#;
    let verdict = judge_build(source).unwrap();
    assert!(
        matches!(
            &verdict,
            RouteVerdict::Rejected { unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CrashCoverage { .. }))
        ),
        "unconditional `crashes? Trap` on private helper must not narrow for callers: {verdict:?}"
    );

    let explicit = source.replace("crashes? Trap", "crashes? Trap x == 0");
    let accepted = judge_build(&explicit).unwrap();
    assert!(
        matches!(accepted, RouteVerdict::Accepted(_)),
        "explicit guarded `crashes? Trap x == 0` must accept when caller proves x > 0: {accepted:?}"
    );
}

/// Erased scalar formals carrying a predicate domain supply their domain
/// predicate in the callee's entry contract and enforce exact qualification at
/// callers and erased local bindings.
#[test]
fn erased_scalar_formals_and_locals_enforce_domain_predicates() {
    let valid = "
domain u32::Positive requires self > 0u32;

machine divide_by_erased(n [erased]: u32 in Positive, x: u32) -> u32
    requires x == (n as -Positive)
    ensures result == 10u32 / x
{
    10u32 / x
}

machine build_entry(p: u32 in Positive) -> u32 {
    let copy [erased]: u32 in Positive = p;
    divide_by_erased(copy, p as -Positive)
}
";
    let verdict = judge_build(valid).expect("qualified erased formal elaborates");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // Negative twin 1: domain predicate gives `n > 0u32`, not `n > 1u32`.
    let too_strong = "
domain u32::Positive requires self > 0u32;

machine claim_gt_one(n [erased]: u32 in Positive, x: u32) -> u32
    requires x == (n as -Positive)
    ensures result > 1u32
{
    x
}

machine build_entry(p: u32 in Positive) -> u32 {
    claim_gt_one(p, p as -Positive)
}
";
    let verdict = judge_build(too_strong).expect("over-strong postcondition elaborates");
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "Positive must not prove x > 1u32: {verdict:?}"
    );

    // Negative twin 2: plain `u32` (even when > 0) does not satisfy `u32 in Positive`.
    let unqualified_arg = "
domain u32::Positive requires self > 0u32;

machine take_pos(n [erased]: u32 in Positive, x: u32) -> u32 requires x == (n as -Positive) { x }

machine build_entry(x: u32) -> u32 requires x > 0u32 {
    take_pos(x, x)
}
";
    let verdict = judge_build(unqualified_arg).expect("plain u32 violation reports as Rejected");
    assert!(
        matches!(
            &verdict,
            RouteVerdict::Rejected { violations, .. }
                if violations.iter().any(|row| row.statement.contains("carries no domain"))
        ),
        "plain u32 must not fill u32 in Positive: {verdict:?}"
    );

    // Negative twin 3: qualified scalar cannot bind an unqualified erased local without `-Positive`.
    let qualified_into_plain = "
domain u32::Positive requires self > 0u32;

machine build_entry(p: u32 in Positive) -> u32 {
    let plain [erased]: u32 = p;
    1u32
}
";
    let verdict =
        judge_build(qualified_into_plain).expect("qualified erased local mismatch reports");
    assert!(
        matches!(
            &verdict,
            RouteVerdict::Rejected { violations, .. } if !violations.is_empty()
        ),
        "u32 in Positive must not bind plain [erased]: u32: {verdict:?}"
    );
}

/// Erased positions accept wholly anonymous integer/float calculations, decimal
/// integer landings, float literals, and wide/unbounded integer literals while
/// rejecting fractional intermediates and unproved contracts.
#[test]
fn erased_terms_support_anonymous_calculations_floats_and_wide_integers() {
    let valid = "
machine check_three(n [erased]: u32, x: u32) -> u32
    requires n == 3u32 && x == n
    ensures result == 3u32
{
    x
}

machine check_float(f [erased]: f64, g [erased]: f64) -> u32
    ensures result == 1u32
{
    1u32
}

machine check_wide(big [erased]: u) -> u32
    requires big > 0u
    ensures result == 1u32
{
    1u32
}

machine build_entry() -> u32 ensures result == 5u32 {
    let sum [erased]: u32 = 1 + 2;
    let dec [erased]: u32 = 3.0e0;
    let half [erased]: f64 = 1.5;
    let combined [erased]: f64 = 1.0 + 2.5;
    let huge [erased]: u = 1000000000000000000000000000000;
    let a: u32 = check_three(sum, 3u32);
    let b: u32 = check_three(dec, 3u32);
    let c: u32 = check_float(half, combined);
    let d: u32 = check_wide(huge);
    a + c + d
}
";
    let verdict = judge_build(valid).expect("erased literals and anonymous calculations elaborate");
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    // Negative twin 1: wrong anonymous value fails callee precondition.
    let wrong_value = "
machine check_three(n [erased]: u32) -> u32 requires n == 3u32 { 3u32 }

machine build_entry() -> u32 {
    check_three(1 + 1)
}
";
    let verdict = judge_build(wrong_value).expect("wrong erased anonymous value elaborates");
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "1 + 1 must not satisfy n == 3u32: {verdict:?}"
    );

    // Negative twin 2: fractional intermediate in an erased anonymous calculation rejects.
    let fractional = "
machine build_entry() -> u32 {
    let bad [erased]: u32 = (5 / 2) * 2;
    1u32
}
";
    let verdict =
        judge_build(fractional).expect("fractional intermediate violation reports as Rejected");
    assert!(
        matches!(
            &verdict,
            RouteVerdict::Rejected { violations, .. }
                if violations.iter().any(|row| row.statement.contains("fractional"))
        ),
        "fractional intermediate in implicit erased landing must reject: {verdict:?}"
    );
}
