//! Products ordered by their factors (`IntegerMultiplyOrder`): from
//! `0 <= a` and `b <= c`, `a * b <= a * c`. A requirement `n <= n * n`
//! needs `0 <= n` and `1 <= n`, read as `n * 1 <= n * n`.

use crate::tests::entryless::judged;
use crate::tests::*;

const SQUARE: &str = r#"
machine need(low: u64, high: u64) requires low <= high {}
machine square(n: u64) requires 1 <= n, n <= 100 {
    need(n, n * n);
}
"#;

const FACTORS: &str = r#"
machine need(low: i64, high: i64) requires low <= high {}
machine scaled(a: i64, b: i64, c: i64)
requires 0 <= a, a <= 100, -100 <= b, b <= c, c <= 100 {
    need(a * b, a * c);
}
"#;

const INVARIANT: &str = r#"
machine need(low: u64, high: u64) requires low <= high {}
machine step(n: u64, acc: u64)
requires 1 <= n, n <= 100, acc <= 10100, acc + (n + 1) * n <= 10100 {
    need(acc + 2 * n, 10100);
}
"#;

fn accepted(text: &str) -> bool {
    matches!(judged(text, false), RouteVerdict::Accepted(_))
}

/// `n <= n * n` from `1 <= n`: the unsigned factor is nonnegative by its
/// carrier, and `1 <= n` orders the other factor.
#[test]
fn a_square_is_at_least_its_positive_root() {
    assert!(accepted(SQUARE));
}

/// Without `1 <= n` the other factor is not ordered, so nothing orders
/// `n` against `n * n`.
#[test]
fn a_square_needs_its_root_at_least_one() {
    assert!(!accepted(
        &SQUARE.replace("requires 1 <= n, n <= 100", "requires n <= 100")
    ));
}

/// `a * b <= a * c` from `0 <= a` and `b <= c`.
#[test]
fn a_nonnegative_factor_keeps_the_order_of_the_other() {
    assert!(accepted(FACTORS));
}

/// A factor that may be negative reverses the order, and a reversed
/// premise orders nothing.
#[test]
fn a_possibly_negative_factor_or_a_reversed_order_proves_nothing() {
    assert!(!accepted(
        &FACTORS.replace("requires 0 <= a,", "requires -1 <= a,")
    ));
    assert!(!accepted(
        &FACTORS.replace("b <= c, c <= 100", "c <= b, c <= 100")
    ));
}

/// A requirement bounded through a product premise: `acc + 2 * n <= acc +
/// (n + 1) * n` by the product step on one summand, then the premise
/// `acc + (n + 1) * n <= 10100`.
#[test]
fn a_product_premise_bounds_a_sum_below_it() {
    assert!(accepted(INVARIANT));
}

/// `3 <= n + 1` does not follow from `1 <= n` (at `n == 1` and `acc ==
/// 10098` the sum is 10101), and a linear premise has no product to reach.
#[test]
fn a_product_premise_bounds_only_what_its_factors_order() {
    assert!(!accepted(
        &INVARIANT.replace("acc + 2 * n,", "acc + 3 * n,")
    ));
    assert!(!accepted(
        &INVARIANT.replace("acc + (n + 1) * n <= 10100", "acc + n <= 10100")
    ));
}

#[test]
fn weighted_budget_can_exclude_the_digit_counters_upper_endpoint() {
    let budget =
        include_str!("../../../../tests/fixtures/proofs/positive/weighted_counter_bound/main.omg");
    let valid = judged(budget, false);
    assert!(matches!(valid, RouteVerdict::Accepted(_)), "{valid:?}");
    // With a budget of 1000, rest=100 and count=9 pass 10 to consume.
    let invalid = judged(&budget.replace("<= 999", "<= 1000"), false);
    assert!(
        matches!(invalid, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind,
                terminal_check_tables::obligations::ObligationKind::CallRequirement { .. }))),
        "{invalid:?}"
    );
}

const WEIGHTED_RETURNS: &str = include_str!(
    "../../../../tests/fixtures/proofs/positive/weighted_normal_return_bound/main.omg"
);

#[test]
fn weighted_bound_uses_both_normal_return_equations() {
    let valid = judged(WEIGHTED_RETURNS, false);
    assert!(matches!(valid, RouteVerdict::Accepted(_)), "{valid:?}");
}

#[test]
fn weighted_bound_reports_a_counterexample_at_the_consuming_call() {
    // Subtracting 99 raises a total of 999 to 1000 on this path.
    let invalid = judged(&WEIGHTED_RETURNS.replace(" - 100", " - 99"), false);
    let RouteVerdict::Rejected { unproved, .. } = &invalid else {
        panic!("{invalid:?}");
    };
    let [row] = unproved.as_slice() else {
        panic!("expected one unproved call requirement: {unproved:?}");
    };
    assert!(matches!(
        row.kind,
        terminal_check_tables::obligations::ObligationKind::CallRequirement { .. }
    ));
    assert!(
        row.statement.contains("for call consume from advance"),
        "{row:?}"
    );
    assert!(row.detail.contains("counterexample:"), "{row:?}");
}

#[test]
fn bit_count_ops_prove_width_upper_bounds_and_reject_tighter_or_bswap() {
    let positive = r#"
use {omega}/language/core/numeric/integer.omg as integer;
use {omega}/language/core/numeric/numeric_policy.omg;

machine check_u64(x: u64) -> u64
ensures result <= 65u64 {
    let tz: u64 = |integer|::trailing_zeros_u64(x);
    let lz: u64 = |integer|::leading_zeros_u64(x);
    // Proving tz <= 64 and lz <= 64 discharges overflow on tz + 1 and lz <= 64.
    match lz <= 64u64 {
        true -> tz + 1u64,
        _ -> 0u64
    }
}

machine check_u32(x: u32) -> u32
ensures result <= 33u32 {
    let tz: u32 = |integer|::trailing_zeros_u32(x);
    let lz: u32 = |integer|::leading_zeros_u32(x);
    match lz <= 32u32 {
        true -> tz + 1u32,
        _ -> 0u32
    }
}
"#;
    assert!(
        accepted(positive),
        "expected trailing_zeros/leading_zeros width bounds to prove: {:?}",
        judged(positive, false)
    );

    // Negative twin 1: input 0 yields 64, so `<= 63` must be refused.
    let too_tight_u64 = r#"
use {omega}/language/core/numeric/integer.omg as integer;
use {omega}/language/core/numeric/numeric_policy.omg;
machine bad_u64(x: u64) -> u64
ensures result <= 63u64 {
    |integer|::trailing_zeros_u64(x)
}
"#;
    assert!(!accepted(too_tight_u64));

    // Negative twin 2: input 0 yields 32, so `<= 31` must be refused.
    let too_tight_u32 = r#"
use {omega}/language/core/numeric/integer.omg as integer;
use {omega}/language/core/numeric/numeric_policy.omg;
machine bad_u32(x: u32) -> u32
ensures result <= 31u32 {
    |integer|::leading_zeros_u32(x)
}
"#;
    assert!(!accepted(too_tight_u32));

    // Negative twin 3: swap_bytes covers the full u64 range, so `<= 64` must be refused.
    let bswap_unbounded = r#"
use {omega}/language/core/numeric/integer.omg as integer;
use {omega}/language/core/numeric/numeric_policy.omg;
machine bad_bswap(x: u64) -> u64
ensures result <= 64u64 {
    |integer|::swap_bytes_u64(x)
}
"#;
    assert!(!accepted(bswap_unbounded));
}
