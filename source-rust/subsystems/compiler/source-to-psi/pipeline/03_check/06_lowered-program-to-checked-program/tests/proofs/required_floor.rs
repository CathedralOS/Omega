//! The required automatic discharge floor proves these programs with no hint
//! (`wiki/spec/proofs/contracts.md`, "Required automatic discharge"), and
//! each twin differs from its positive in one input the floor depends on.
//!
//! Landing: an operand whose literal bounds meet is that literal ("An
//! operand's bounds are the tightest literal bounds order reasoning gives
//! it"). `(prefix - 496) + a32` equals `a32` because `prefix` is exactly 496;
//! the twin subtracts 495, and `result == a32` is then false.
//!
//! Case splits: "A disjunctive premise whose atoms share a subject with the
//! goal is split". The same contradictory disjunction over `x` proves
//! `10 <= x` but is not split for `10 <= y`.

#[path = "../support/source_handoff.rs"]
mod source;

use source::Program;

const LANDED: &str = include_str!("../fixtures/required_floor/pass/landed_prefix/main.omg");
const UNLANDED: &str = include_str!("../fixtures/required_floor/fail/unlanded_prefix/main.omg");
const SHARED: &str = include_str!("../fixtures/required_floor/pass/shared_subject/main.omg");
const UNRELATED: &str = include_str!("../fixtures/required_floor/fail/unrelated_subject/main.omg");

/// The program text after its leading comment.
fn body(source: &str) -> &str {
    let start = source.find("machine").unwrap();
    &source[start..]
}

#[test]
fn an_operand_fixed_by_its_bounds_lands_on_its_literal() {
    Program::of(LANDED).judged(|_| {}).accepted();
}

#[test]
fn an_operand_landed_one_away_does_not_prove_the_equality() {
    assert_eq!(
        body(LANDED).replace("(prefix - 496u64)", "(prefix - 495u64)"),
        body(UNLANDED)
    );
    let rejection = Program::of(UNLANDED).judged(|_| {}).rejected();
    // The `ensures` at the one exit is what fails.
    assert_eq!(
        rejection.unproved,
        ["NormalGuarantee { exit: EdgeId(1), clause: 0, published: ObligationId(1) }"],
        "{rejection:?}"
    );
}

#[test]
fn a_disjunction_sharing_the_goals_subject_is_split() {
    Program::of(SHARED).judged(|_| {}).accepted();
}

#[test]
fn a_disjunction_sharing_no_subject_with_the_goal_is_not_split() {
    assert_eq!(
        body(SHARED).replace("x - 10u64", "y - 10u64"),
        body(UNRELATED)
    );
    let rejection = Program::of(UNRELATED).judged_floor_only().rejected();
    // The subtraction's safety is what fails; under `--floor-only`, the
    // contradictory requirement over `x` is not split to discharge `y - 10`.
    assert_eq!(
        rejection.unproved,
        ["OperationSafety { site: Operation(OperationId(2)) }"],
        "{rejection:?}"
    );
}

#[test]
fn spec_get_and_area_pass_under_floor_only_and_twins_reject_with_counterexamples() {
    let get_pass = "\
machine get(items: @[u8], i: u64, n: u64) -> u8
requires i < n && n <= items.length
{
    items[i]
}
machine main() {}";
    Program::of(get_pass).judged_floor_only().accepted();

    // Negative twin: `i <= n` does not establish `i < items.length`.
    let get_fail = "\
machine get(items: @[u8], i: u64, n: u64) -> u8
requires i <= n && n <= items.length
{
    items[i]
}
machine main() {}";
    let rejection = Program::of(get_fail).judged_floor_only().rejected();
    assert!(
        rejection.unproved_details.iter().any(|detail| detail
            .contains("does not follow from the premises in scope")
            && detail.contains("counterexample:")),
        "{rejection:?}"
    );

    // Spec `area(count, size)` plus range feeding into order reasoning.
    let area_pass = "\
machine area(count: u32, size: u32, limit: u32) -> u32
requires count <= 1000u32 && size <= 1000u32 && 1000000u32 < limit
ensures result < limit
{
    count * size
}
machine main() {}";
    Program::of(area_pass).judged_floor_only().accepted();

    // Negative twin: `count <= 1001u32` allows product 1_001_000 which does not satisfy `result <= 1_000_000`.
    let area_fail = "\
machine area(count: u32, size: u32) -> u32
requires count <= 1001u32 && size <= 1000u32
ensures result <= 1000000u32
{
    count * size
}
machine main() {}";
    Program::of(area_fail).judged_floor_only().rejected();
}

#[test]
fn order_chains_inequality_discreteness_and_unreachable_pass_under_floor_only() {
    // 8-step order chain, `a < b -> a + 1 <= b`, `!=` implied by strict order,
    // equality substitution, and unreachable-path contradiction.
    let source = "\
machine chain8(
    a0: u64, a1: u64, a2: u64, a3: u64,
    a4: u64, a5: u64, a6: u64, a7: u64, a8: u64
) -> u64
requires a0 <= a1 && a1 <= a2 && a2 <= a3 && a3 <= a4
requires a4 <= a5 && a5 <= a6 && a6 <= a7 && a7 <= a8
ensures a0 <= a8
{
    a0
}

machine discrete_and_neq(a: u64, b: u64) -> u64
requires a < b && b < 1000u64
ensures result <= b && a != b
{
    a + 1u64
}

machine eq_sub(a: u64, b: u64, c: u64) -> u64
requires a == b && b < c
ensures a < c
{
    a
}

machine unreachable(a: u64, b: u64, x: u64) -> u64
requires a < b && b < a
ensures x == 42u64
{
    x
}

machine main() {}";
    Program::of(source).judged_floor_only().accepted();
}

#[test]
fn range_propagation_across_operations_and_nonzero_divisor_pass_under_floor_only() {
    let source = "\
machine ranges(a: u32, b: u32, x: u32, y: u32) -> u32
requires a <= 100u32 && b <= 50u32 && x >= 1u32 && x <= 10u32 && y >= 1u32 && y <= 10u32
ensures result <= 150u32
{
    let sum: u32 = a + b;
    let denom: u32 = x + y;
    let q: u32 = sum / denom;
    let r: u32 = sum % denom;
    let s: u32 = (x << 2u32) >> 1u32;
    let w: u64 = sum as u64;
    let back: u32 = w as u32;
    back
}
machine main() {}";
    Program::of(source).judged_floor_only().accepted();
}

#[test]
fn three_arm_disjunction_and_multi_disjunction_split_under_floor_only() {
    let source = "\
machine three_arms(x: u64) -> u64
requires (x == 1u64 || x == 2u64 || x == 3u64)
ensures result <= 10u64
{
    x + 7u64
}

machine two_disjunctions(x: u64, y: u64) -> u64
requires (x == 1u64 || x == 2u64) && (y == 10u64 || y == 20u64)
ensures result <= 22u64
{
    x + y
}

machine main() {}";
    Program::of(source).judged_floor_only().accepted();
}

#[test]
fn must_reject_order_goals_report_counterexamples_and_halves_does_not() {
    // Missing middle link: a < b && c < d does not imply a < d.
    let missing_link = "\
machine missing_link(a: u64, b: u64, c: u64, d: u64) -> u64
requires a < b && c < d
ensures a < d
{
    a
}
machine main() {}";
    let rejection = Program::of(missing_link).judged_floor_only().rejected();
    assert!(
        rejection.unproved_details.iter().any(|detail| detail
            .contains("does not follow from the premises in scope")
            && detail.contains("counterexample:")
            && detail.contains("a = ")
            && detail.contains("d = ")),
        "{rejection:?}"
    );

    // Index bounded by wrong slice length.
    let wrong_slice = "\
machine wrong(items: @[u8], other: @[u8], i: u64) -> u8
requires i < other.length
{
    items[i]
}
machine main() {}";
    let rejection = Program::of(wrong_slice).judged_floor_only().rejected();
    assert!(
        rejection.unproved_details.iter().any(|detail| detail
            .contains("does not follow from the premises in scope")
            && detail.contains("counterexample:")),
        "{rejection:?}"
    );

    // `halves`: 2 * i <= n && n <= 2 * j implies i <= j, outside the floor,
    // must NOT emit a false counterexample.
    let halves = "\
machine halves(i: u64, j: u64, n: u64) -> u64
requires i <= 1000u64 && j <= 1000u64 && 2u64 * i <= n && n <= 2u64 * j
ensures i <= j
{
    i
}
machine main() {}";
    for verdict in [
        Program::of(halves).judged(|_| {}),
        Program::of(halves).judged_floor_only(),
    ] {
        let rejection = verdict.rejected();
        assert!(
            rejection
                .unproved_details
                .iter()
                .all(|detail| !detail.contains("counterexample:")),
            "halves must not emit a spurious counterexample: {rejection:?}"
        );
    }
}

const FOUNDATION: &str =
    include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");

#[test]
fn record_identity_and_mixed_signed_unsigned_order_pass_under_floor_only() {
    let with_foundation = |source: &str| {
        Program::try_of(&[
            ("core/proof/foundation.omg", FOUNDATION),
            ("product/main.omg", source),
        ])
        .unwrap()
    };
    // Record identity from field identities (`contracts.md#record-identity-from-field-identities`).
    let record_pass = "\
use {omega}/language/core/proof/foundation.omg as proof;
data Pair { first: u64; second: u64; }
machine same_pair(left: Pair, right: Pair)
requires left.first == right.first && left.second == right.second
ensures |proof|::Identity::<Pair>(left, right)
{}
machine main() {}";
    with_foundation(record_pass).judged_floor_only().accepted();

    // Missing one field identity reports the missing field.
    let record_fail = "\
use {omega}/language/core/proof/foundation.omg as proof;
data Pair { first: u64; second: u64; }
machine same_pair(left: Pair, right: Pair)
requires left.first == right.first
ensures |proof|::Identity::<Pair>(left, right)
{}
machine main() {}";
    let rejection = with_foundation(record_fail).judged_floor_only().rejected();
    assert!(
        rejection
            .unproved_details
            .iter()
            .any(|detail| detail.contains("second")),
        "{rejection:?}"
    );

    // Mixed signed/unsigned order reasoning (`i32` / `u64`).
    let mixed = "\
machine mixed_order(a: i32, b: u64, c: i32) -> i32
requires a >= 0i32 && a <= b && b < c
ensures a < c
{
    a
}
machine main() {}";
    Program::of(mixed).judged_floor_only().accepted();
}

#[test]
fn beyond_floor_obligations_pass_default_reject_floor_only_and_pass_with_branch_or_lemma() {
    // Multi-variable linear combination `(a + b) - b == a` and nonlinear/modular
    // `(2 * x) % 2 == 0` are beyond the required automatic discharge floor.
    let linear_beyond = "\
machine cancel_addend(a: u64, b: u64) -> u64
requires a <= 1000u64 && b <= 1000u64
ensures result == a
{
    (a + b) - b
}
machine main() {}";
    Program::of(linear_beyond).judged(|_| {}).accepted();
    let rejection = Program::of(linear_beyond).judged_floor_only().rejected();
    assert!(
        rejection
            .unproved_details
            .iter()
            .any(|detail| detail.contains("beyond the required automatic discharge floor")),
        "{rejection:?}"
    );

    let remainder_beyond = "\
machine even_remainder(x: u64) -> u64
requires x <= 1000u64
ensures result == 0u64
{
    (2u64 * x) % 2u64
}
machine main() {}";
    Program::of(remainder_beyond).judged(|_| {}).accepted();
    let rejection = Program::of(remainder_beyond).judged_floor_only().rejected();
    assert!(
        rejection
            .unproved_details
            .iter()
            .any(|detail| detail.contains("beyond the required automatic discharge floor")),
        "{rejection:?}"
    );

    // Explicitly branching (or calling a machine whose contract supplies the fact)
    // still works normally under `--floor-only`.
    let explicit_branch = "\
machine even_remainder_checked(x: u64) -> u64
requires x <= 1000u64
ensures result == 0u64
{
    let r: u64 = (2u64 * x) % 2u64;
    transition r == 0u64 {
        true -> r,
        _ -> 0u64,
    }
}
machine main() {}";
    Program::of(explicit_branch).judged_floor_only().accepted();
}

#[test]
fn disjoint_bounds_beyond_128_bits_prove_a_strict_guarantee() {
    let valid = "machine separated(low: u257, high: u257)
requires low <= 340282366920938463463374607431768211456u257
requires high >= 340282366920938463463374607431768211457u257
ensures low < high {}
machine main() { separated(0u257, 340282366920938463463374607431768211457u257); }";
    let extra_bound = valid.replace(
        "low <= 340282366920938463463374607431768211456u257",
        "low <= 340282366920938463463374607431768211456u257 && low <= 340282366920938463463374607431768211473u257",
    );
    let exact = valid.replace("low <=", "low ==").replace(
        "separated(0u257",
        "separated(340282366920938463463374607431768211456u257",
    );
    let linked = "machine separated(low: u257, middle: u257, high: u257)
requires low <= middle
requires middle <= 340282366920938463463374607431768211456u257
requires high >= 340282366920938463463374607431768211457u257
ensures low < high {}
machine main() { separated(0u257, 1u257, 340282366920938463463374607431768211457u257); }";
    for source in [valid, &extra_bound, &exact, linked] {
        let verdict = Program::of(source).judged_floor_only();
        assert!(
            matches!(verdict, source::Verdict::Accepted),
            "{source}\n{verdict:?}"
        );
        let touching = source.replace(
            "high >= 340282366920938463463374607431768211457",
            "high >= 340282366920938463463374607431768211456",
        );
        let rejection = Program::of(&touching).judged_floor_only().rejected();
        assert_eq!(rejection.unproved.len(), 1, "{rejection:?}");
        assert!(
            rejection.unproved[0].starts_with("NormalGuarantee"),
            "{rejection:?}"
        );
    }
}

#[test]
fn intermediate_carrier_bounds_prove_strict_order() {
    let valid = "machine separated(low: u257, middle: u129, high: u257)
requires low <= middle
requires high >= 680564733841876926926749214863536422912u257
ensures low < high {}
machine main() { separated(0u257, 1u129, 680564733841876926926749214863536422912u257); }";
    Program::of(valid).judged_floor_only().accepted();
    let touching = valid.replace(
        "high >= 680564733841876926926749214863536422912",
        "high >= 680564733841876926926749214863536422911",
    );
    let rejection = Program::of(&touching).judged_floor_only().rejected();
    assert_eq!(rejection.unproved.len(), 1, "{rejection:?}");
    assert!(
        rejection.unproved[0].starts_with("NormalGuarantee"),
        "{rejection:?}"
    );
}

#[test]
fn product_bounds_use_transitive_wide_operand_bounds() {
    let source = "machine doubled(x: u257, limit: u257) -> u257
requires x <= limit
requires limit <= 340282366920938463463374607431768211456u257
ensures result <= 680564733841876926926749214863536422912u257
{ x * 2u257 }
machine main() { _ = doubled(1u257, 2u257); }";
    let composed = source
        .replace("x * 2u257", "let twice: u257 = x * 2u257; twice * 2u257")
        .replace(
            "680564733841876926926749214863536422912u257",
            "1361129467683753853853498429727072845824u257",
        );
    for source in [source, &composed] {
        Program::of(source).judged_floor_only().accepted();
        let loose = source.replace("768211456u257", "768211457u257");
        let refusal = Program::of(&loose).judged_floor_only().rejected();
        assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
        assert!(
            refusal.unproved[0].starts_with("NormalGuarantee"),
            "{refusal:?}"
        );
    }
}

#[test]
fn wide_saturating_sums_and_differences_keep_result_bounds() {
    let one = bignum::BigInt::from_u64(1);
    let unit = one.shl_bits(128);
    let upper = unit.shl_bits(1);
    for subtract in [false, true] {
        let (premise, operator, correct) = if subtract {
            (format!("{unit}u257 <= y"), "-|", unit.clone())
        } else {
            (format!("y <= {unit}u257"), "+|", upper.add(&unit))
        };
        let program = |result| {
            format!(
                "machine bounded(x: u257, y: u257) -> u257
requires x <= {upper}u257
requires {premise}
ensures result <= {result}u257
{{ x {operator} y }}
machine main() {{ _ = bounded(1u257, {unit}u257); }}"
            )
        };
        Program::of(&program(correct.clone()))
            .judged_floor_only()
            .accepted();
        let refusal = Program::of(&program(correct.sub(&one)))
            .judged_floor_only()
            .rejected();
        assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
        assert!(
            refusal.unproved[0].starts_with("NormalGuarantee"),
            "{refusal:?}"
        );
    }
}

#[test]
fn wide_wrapping_sums_and_differences_keep_bounds_when_they_fit() {
    let one = bignum::BigInt::from_u64(1);
    let unit = one.shl_bits(128);
    let upper = unit.shl_bits(1);
    for (operator, correct) in [("+%", upper.add(&unit)), ("-%", upper.clone())] {
        let program = |result| {
            format!(
                "machine bounded(x: u257, y: u257) -> u257
requires {unit}u257 <= x
requires x <= {upper}u257
requires y <= {unit}u257
ensures result <= {result}u257
{{ x {operator} y }}
machine main() {{ _ = bounded({unit}u257, {unit}u257); }}"
            )
        };
        let source = program(correct.clone());
        let verdict = Program::of(&source).judged_floor_only();
        assert!(
            matches!(verdict, source::Verdict::Accepted),
            "{source}\n{verdict:?}"
        );
        let refusal = Program::of(&program(correct.sub(&one)))
            .judged_floor_only()
            .rejected();
        assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
        assert!(
            refusal.unproved[0].starts_with("NormalGuarantee"),
            "{refusal:?}"
        );
    }
}

#[test]
fn an_intermediate_sum_keeps_a_bound_above_128_bits() {
    let one = bignum::BigInt::from_u64(1);
    let increment = one.shl_bits(128);
    let cutoff = one.shl_bits(257).sub(&one).sub(&increment.shl_bits(1));
    let program = |limit| {
        format!(
            "machine step(x: u257) -> u257
requires x <= {limit}u257
{{ let n: u257 = x + {increment}u257; n + {increment}u257 }}
machine main() {{ _ = step(1u257); }}"
        )
    };
    Program::of(&program(cutoff.clone()))
        .judged_floor_only()
        .accepted();
    let refusal = Program::of(&program(cutoff.add(&one)))
        .judged_floor_only()
        .rejected();
    assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
    assert!(
        refusal.unproved[0].starts_with("OperationSafety"),
        "{refusal:?}"
    );
}

#[test]
fn second_multiplication_refuses_the_first_overflowing_input() {
    let cutoff = bignum::BigInt::from_u64(1).shl_bits(255);
    let program = |limit| {
        format!(
            "machine doubled(x: u257, limit: u257) -> u257
requires x <= limit
requires limit <= {limit}u257
{{ let twice: u257 = x * 2u257; twice * 2u257 }}
machine main() {{ _ = doubled(1u257, 2u257); }}"
        )
    };
    Program::of(&program(cutoff.sub(&bignum::BigInt::from_u64(1))))
        .judged_floor_only()
        .accepted();
    let refusal = Program::of(&program(cutoff)).judged_floor_only().rejected();
    assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
    assert!(
        refusal.unproved[0].starts_with("OperationSafety"),
        "{refusal:?}"
    );
}

#[test]
fn wide_quotient_bounds_preserve_truncation() {
    let source = "machine half(x: u257, limit: u257) -> u257
requires x <= limit
requires limit <= 1361129467683753853853498429727072845824u257
ensures result <= 680564733841876926926749214863536422912u257
{ x / 2u257 }
machine main() { _ = half(2u257, 2u257); }";
    Program::of(source).judged_floor_only().accepted();
    let odd = source.replace("7072845824u257", "7072845825u257");
    Program::of(&odd).judged_floor_only().accepted();
    let loose = source.replace("7072845824u257", "7072845826u257");
    let refusal = Program::of(&loose).judged_floor_only().rejected();
    assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
    assert!(
        refusal.unproved[0].starts_with("NormalGuarantee"),
        "{refusal:?}"
    );
}

#[test]
fn wide_remainder_is_strictly_below_its_positive_divisor() {
    let source = "machine remainder(x: u257, limit: u257) -> u257
requires x <= limit
requires limit <= 1361129467683753853853498429727072845824u257
ensures result <= 680564733841876926926749214863536422912u257
{ x % 680564733841876926926749214863536422913u257 }
machine main() { _ = remainder(2u257, 2u257); }";
    Program::of(source).judged_floor_only().accepted();
    let loose = source.replace("536422913u257", "536422914u257");
    let refusal = Program::of(&loose).judged_floor_only().rejected();
    assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
    assert!(
        refusal.unproved[0].starts_with("NormalGuarantee"),
        "{refusal:?}"
    );
}

#[test]
fn signed_remainder_uses_both_ends_of_the_divisor_interval() {
    for negative in [false, true] {
        let program = |magnitude: i32| {
            let (lower, upper, divisor) = if negative {
                (-magnitude, -2, -3)
            } else {
                (2, magnitude, 3)
            };
            format!(
                "machine bounded(value: i257, divisor: i257) -> i257
requires {lower}i257 <= divisor
requires divisor <= {upper}i257
ensures -4i257 <= result
ensures result <= 4i257
{{ value % divisor }}
machine main() {{ _ = bounded(-10i257, {divisor}i257); }}"
            )
        };
        Program::of(&program(5)).judged_floor_only().accepted();
        let refusal = Program::of(&program(6)).judged_floor_only().rejected();
        assert_eq!(refusal.unproved.len(), 2, "{refusal:?}");
        assert!(
            refusal
                .unproved
                .iter()
                .all(|error| error.starts_with("NormalGuarantee")),
            "{refusal:?}"
        );
    }
}

#[test]
fn a_wide_runtime_divisor_keeps_remainder_contracts_in_the_floor() {
    let one = bignum::BigInt::from_u64(1);
    let unit = one.shl_bits(128);
    let near = unit.shl_bits(1);
    let far = near.add(&unit);
    for (lower, upper) in [(near.clone(), far.clone()), (far.negate(), near.negate())] {
        let program = |bound| {
            format!(
                "machine bounded(value: i257, divisor: i257) -> i257
requires {min_value}i257 <= value
requires value <= {max_value}i257
requires {lower}i257 <= divisor
requires divisor <= {upper}i257
ensures result <= {bound}i257
{{ value % divisor }}
machine main() {{ _ = bounded({input}i257, {lower}i257); }}",
                min_value = unit.shl_bits(2),
                max_value = far.shl_bits(1),
                input = near.add(&far),
            )
        };
        let maximum = far.sub(&one);
        Program::of(&program(maximum.clone()))
            .judged_floor_only()
            .accepted();
        let refusal = Program::of(&program(maximum.sub(&one)))
            .judged_floor_only()
            .rejected();
        assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
        assert!(
            refusal.unproved[0].starts_with("NormalGuarantee"),
            "{refusal:?}"
        );
    }
}

#[test]
fn a_computed_limit_bounds_a_value_with_a_wide_offset() {
    let one = bignum::BigInt::from_u64(1);
    let offset = one.shl_bits(128);
    let mask = offset.shl_bits(1).sub(&one);
    for subtract in [false, true] {
        let (operator, safety, bound) = if subtract {
            ("-", format!("{offset}u257 <= x"), mask.add(&offset))
        } else {
            (
                "+",
                format!("x <= {}u257", one.shl_bits(256)),
                mask.sub(&offset),
            )
        };
        let program = |guarantee| {
            format!(
                "machine bounded(x: u257, y: u257) -> u257
requires {safety}
requires y <= {mask}u257
requires x {operator} {offset}u257 <= (y | {mask}u257)
ensures result <= {guarantee}u257
{{ x }}
machine main() {{ _ = bounded({bound}u257, 0u257); }}"
            )
        };
        Program::of(&program(bound.clone()))
            .judged_floor_only()
            .accepted();
        let refusal = Program::of(&program(bound.sub(&one)))
            .judged_floor_only()
            .rejected();
        assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
        assert!(
            refusal.unproved[0].starts_with("NormalGuarantee"),
            "{refusal:?}"
        );
    }
}

#[test]
fn a_computed_wide_bound_reaches_a_borrowed_member() {
    let one = bignum::BigInt::from_u64(1);
    let mask = one.shl_bits(129).sub(&one);
    let program = |maximum| {
        format!(
            "data Packet [copy] {{ value: u257; }}
machine bounded(p: @Packet, x: u257) -> u257
requires x <= {mask}u257
requires p.value <= (x | {mask}u257)
ensures result <= {maximum}u257
{{ p.value }}
machine main() {{
    let p: Packet = Packet {{ value: {mask}u257 }};
    _ = bounded(@p, 0u257);
}}"
        )
    };
    Program::of(&program(mask.clone()))
        .judged_floor_only()
        .accepted();
    let refusal = Program::of(&program(mask.sub(&one)))
        .judged_floor_only()
        .rejected();
    assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
    assert!(
        refusal.unproved[0].starts_with("NormalGuarantee"),
        "{refusal:?}"
    );
}

#[test]
fn a_branch_bound_on_an_addend_limits_the_other_operand() {
    let positive = include_str!("../fixtures/required_floor/pass/branch_addend_bound/main.omg");
    let negative = include_str!("../fixtures/required_floor/fail/branch_addend_bound/main.omg");
    assert_eq!(positive.replace("needed == 2", "needed == 1"), negative);
    Program::of(positive).judged_floor_only().accepted();
    let rejection = Program::of(negative).judged_floor_only().rejected();
    assert!(
        rejection.unproved.len() == 1 && rejection.unproved[0].starts_with("CallRequirement"),
        "{rejection:?}"
    );
}

#[test]
fn a_wide_or_mask_preserves_the_result_bound() {
    let one = bignum::BigInt::from_u64(1);
    let mask = one.shl_bits(129).sub(&one);
    let program = |maximum| {
        format!(
            "machine bounded(x: u257) -> u257
requires x <= {mask}u257
ensures result <= {maximum}u257
{{ x | {mask}u257 }}
machine main() {{ _ = bounded(0u257); }}"
        )
    };
    Program::of(&program(mask.clone()))
        .judged_floor_only()
        .accepted();
    let refusal = Program::of(&program(mask.sub(&one)))
        .judged_floor_only()
        .rejected();
    assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
    assert!(
        refusal.unproved[0].starts_with("NormalGuarantee"),
        "{refusal:?}"
    );
}

#[test]
fn wide_right_shift_maps_the_operands_upper_bound() {
    let source = "machine half(x: u257, limit: u257) -> u257
requires x <= limit
requires limit <= 1361129467683753853853498429727072845824u257
ensures result <= 680564733841876926926749214863536422912u257
{ x >> 1u257 }
machine main() { _ = half(2u257, 2u257); }";
    Program::of(source).judged_floor_only().accepted();
    let loose = source.replace("7072845824u257", "7072845826u257");
    let refusal = Program::of(&loose).judged_floor_only().rejected();
    assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
    assert!(
        refusal.unproved[0].starts_with("NormalGuarantee"),
        "{refusal:?}"
    );
}

#[test]
fn a_wide_right_shift_uses_the_runtime_count_interval() {
    let program = |minimum| {
        format!(
            "machine half(x: u257, count: u257) -> u257
requires x <= 1361129467683753853853498429727072845824u257
requires count >= {minimum}u257
requires count <= 2u257
ensures result <= 680564733841876926926749214863536422912u257
{{ x >> count }}
machine main() {{ _ = half(12u257, 1u257); }}"
        )
    };
    Program::of(&program(1)).judged_floor_only().accepted();
    let refusal = Program::of(&program(0)).judged_floor_only().rejected();
    assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
    assert!(
        refusal.unproved[0].starts_with("NormalGuarantee"),
        "{refusal:?}"
    );
}

#[test]
fn a_wide_left_shift_proves_safety_before_using_its_result() {
    let source = "machine double(x: u257, limit: u257) -> u257
requires x <= limit
requires limit <= 1361129467683753853853498429727072845824u257
ensures result <= 2722258935367507707706996859454145691648u257
{ x << 1u257 }
machine main() { _ = double(2u257, 2u257); }";
    Program::of(source).judged_floor_only().accepted();
    let loose = source.replace("7072845824u257", "7072845825u257");
    let refusal = Program::of(&loose).judged_floor_only().rejected();
    assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
    assert!(
        refusal.unproved[0].starts_with("NormalGuarantee"),
        "{refusal:?}"
    );
}

#[test]
fn left_shift_overflow_is_refused_at_the_operation_for_each_carrier() {
    let one = bignum::BigInt::from_i64(1);
    for width in [128, 257] {
        let overflowing = one.shl_bits(width - 1);
        let program = |limit| {
            format!(
                "machine doubled(x: u{width}) -> u{width}
requires x <= {limit}u{width}
{{ x << 1u{width} }}
machine main() {{ _ = doubled(2u{width}); }}"
            )
        };
        let safe = program(overflowing.sub(&one));
        Program::of(&safe).judged_floor_only().accepted();
        let source = program(overflowing);
        let refusal = Program::of(&source).judged_floor_only().rejected();
        assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
        assert!(
            refusal.unproved[0].starts_with("OperationSafety"),
            "{refusal:?}"
        );
    }
}

#[test]
fn an_indexed_conjunct_keeps_the_range_of_its_index() {
    let source = "data Rows { seen: [bool; 32]; indices: [u64; 64]; }
        machine f(rows: @Rows, edge: u64) -> u32 {
            transition edge < 64 {
                false -> 0u32,
                true -> {
                    let index: u64 = rows.indices[edge];
                    transition index < 32 && rows.seen[index] {
                        true -> index as u32, false -> 0u32
                    }
                }
            }
        }";
    // Both the ordinary checker and the required floor must carry the
    // guard past the indexed read. Its false edge offers no such bound.
    let program = Program::of(source);
    program.judged(|_| {}).accepted();
    program.judged_floor_only().accepted();
    let other = source.replace(
        "index < 32 && rows.seen[index]",
        "edge < 32 && rows.seen[edge]",
    );
    let wrong_edge = source.replace(
        "true -> index as u32, false -> 0u32",
        "true -> 0u32, false -> index as u32",
    );
    for unsafe_cast in [other, wrong_edge] {
        let program = Program::of(&unsafe_cast);
        for refusal in [
            program.judged(|_| {}).rejected(),
            program.judged_floor_only().rejected(),
        ] {
            assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
            assert!(
                refusal.unproved[0].starts_with("OperationSafety"),
                "{refusal:?}"
            );
        }
    }
}

#[test]
fn strict_order_gives_the_difference_a_positive_lower_bound() {
    for ty in ["u8", "u64"] {
        let source = format!(
            "machine gap(x: {ty}, y: {ty}) -> {ty} {{
                transition x > y {{
                    true -> (x - y) - 1{ty},
                    false -> 0{ty}
                }}
            }}"
        );
        for safe in [&source, &source.replace("x > y", "y < x")] {
            let program = Program::of(safe);
            program.judged(|_| {}).accepted();
            program.judged_floor_only().accepted();
        }
        for unsafe_gap in [
            source.replace("x > y", "x >= y"),
            source.replace(") - 1", ") - 2"),
        ] {
            let program = Program::of(&unsafe_gap);
            for refusal in [
                program.judged(|_| {}).rejected(),
                program.judged_floor_only().rejected(),
            ] {
                assert_eq!(refusal.unproved.len(), 1, "{refusal:?}");
                assert!(
                    refusal.unproved[0].starts_with("OperationSafety"),
                    "{refusal:?}"
                );
            }
        }
    }
}

#[test]
fn masked_index_keeps_the_strict_guard_at_a_call() {
    let guarded = include_str!("../fixtures/required_floor/pass/masked_index/main.omg");
    let inclusive = include_str!("../fixtures/required_floor/fail/masked_index/main.omg");
    assert_eq!(guarded.replace("index < size", "index <= size"), inclusive);
    Program::of(guarded).judged_floor_only().accepted();
    Program::of(guarded).judged(|_| {}).accepted();
    // At trial 256 and size 1 the guard holds but the wider mask yields 256.
    let wider = guarded.replace("fetch(bytes, index)", "fetch(bytes, trial & 511)");
    let mismatch = Program::of(&wider).judged(|_| {}).rejected();
    assert!(
        mismatch.unproved.len() == 1
            && mismatch.unproved[0].contains("call fetch from observe: trial & 511 < bytes.length"),
        "{mismatch:?}"
    );
    let rejection = Program::of(inclusive).judged_floor_only().rejected();
    assert!(
        rejection.unproved.len() == 1 && rejection.unproved[0].starts_with("CallRequirement"),
        "{rejection:?}"
    );
}
