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
