//! End-to-end delivery checks for exact mathematical `/` returning `Rat`,
//! checked `|integer|::quotient` and `|integer|::remainder`, zero-divisor
//! formation guards, computational division/remainder proof bridges, and
//! migrated `proof_integer_quotient_remainder` witnesses
//! (`wiki/spec/language/numeric_values.md#mathematical-division`,
//! `wiki/spec/proofs/contracts.md#total-arithmetic`).

#[path = "../../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;

fn run_single_file(name: &str, source: &str) -> std::process::Output {
    let scratch = TemporaryDirectory::create(name, false).unwrap();
    let main_path = scratch.path().join("main.omg");
    std::fs::write(&main_path, source).unwrap();
    project::omega(scratch.path(), &["run", "main.omg"])
}

fn check_single_file(name: &str, source: &str) -> std::process::Output {
    let scratch = TemporaryDirectory::create(name, false).unwrap();
    let main_path = scratch.path().join("main.omg");
    std::fs::write(&main_path, source).unwrap();
    project::omega(scratch.path(), &["--check", "main.omg"])
}

#[test]
fn migrated_proof_integer_quotient_remainder_passes_in_psi() {
    let source = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/numeric/integer.omg;

machine signs()
ensures
    |integer|::quotient(embed(-7i32), 2) == -3,
    |integer|::quotient(embed(7i32), -2) == -3,
    |integer|::quotient(embed(-7i32), -2) == 3,
    |integer|::quotient(embed(7i32), 2) == 3,
    embed(-7i32) % 2 == -1,
    embed(7i32) % -2 == 1,
    embed(-7i32) % -2 == -1,
    embed(7i32) % 2 == 1,
    |integer|::remainder(embed(-7i32), 2) == -1,
    |integer|::quotient(embed(18446744073709551615u64) + 1, 2) == 9223372036854775808,
    (embed(18446744073709551615u64) + 2) % 2 == 1
{}

machine main() {
    signs();
    quotient_bounds(7);
    rational_bounds(8);
    anonymous_operands();
    unbounded();
    remainder_bounds(7, 2);
    remainder_window(14);
    nonzero_divisor(2);
    positive_divisor(2);
    negative_divisor(-2);
    guarded_quotient(2);
    guarded_quotient(0);
    guarded_remainder(2);
    guarded_remainder(0);
    guarded_integer_pattern(2);
    guarded_integer_pattern(0);
    ordered_quotient_premise(2);
    named_nonzero_premise(2);
    ordered_patterns(2);
    ordered_patterns(0);
}

machine quotient_bounds(value: i32)
requires value >= 0, value <= 9
ensures
    |integer|::quotient(embed(value), 2) >= 0,
    |integer|::quotient(embed(value), 2) <= 4
{}

machine rational_bounds(value: i32)
requires value >= 0, value <= 8
ensures
    embed(value) / 2 >= 0,
    embed(value) / 2 <= 4
{}

machine anonymous_operands()
ensures
    |integer|::quotient(embed(7i32), 1 + 1) == 3,
    embed(7i32) % (1 + 1) == 1,
    |integer|::quotient(5 + 2, embed(2i32)) == 3,
    |integer|::quotient(embed(7i32), 1 / 2 * 4) == 3,
    embed(7i32) / (1 / 2 * 4) == 7 / 2,
    embed(7i32) % (1.5 + 0.5) == 1
{}

// The dividend exceeds 128 bits; no host-width landing is involved.
machine unbounded()
ensures
    |integer|::quotient((embed(18446744073709551615u64) + 1) * (embed(18446744073709551615u64) + 1) * 2 + 1, 2) == (embed(18446744073709551615u64) + 1) * (embed(18446744073709551615u64) + 1),
    ((embed(18446744073709551615u64) + 1) * (embed(18446744073709551615u64) + 1) * 2 + 1) % 2 == 1,
    7 / 2 == 3.5
{}

machine remainder_bounds(value: i32, divisor: i32)
requires divisor == 2
ensures embed(value) % embed(divisor) >= -1, embed(value) % embed(divisor) <= 1
{}

machine remainder_window(value: i32)
requires value >= 13, value <= 15
ensures embed(value) % 8 >= 5, embed(value) % 8 <= 7
{}

// Formation consumes only prior facts, including unequal and ordered bounds.
machine nonzero_divisor(divisor: i32)
requires divisor != 0
ensures
    |integer|::quotient(embed(7i32), embed(divisor)) == |integer|::quotient(embed(7i32), embed(divisor)),
    embed(7i32) % embed(divisor) == embed(7i32) % embed(divisor),
    embed(7i32) / embed(divisor) == embed(7i32) / embed(divisor)
{}

machine positive_divisor(divisor: i32)
requires embed(divisor) > 0
ensures
    |integer|::quotient(embed(7i32), embed(divisor)) == |integer|::quotient(embed(7i32), embed(divisor)),
    embed(7i32) / embed(divisor) == embed(7i32) / embed(divisor)
{}

machine negative_divisor(divisor: i32)
requires divisor < 0
ensures embed(7i32) % embed(divisor) == embed(7i32) % embed(divisor)
{}

// Each partial term forms only on its nonzero edge, including earlier failures.
machine guarded_quotient(divisor: i32)
requires (match divisor != 0 {
    true -> |integer|::quotient(embed(7i32), embed(divisor)),
    _ -> embed(0i32)
}) >= embed(0i32)
{}

machine guarded_remainder(divisor: i32)
requires (match divisor == 0 {
    true -> embed(0i32),
    _ -> embed(7i32) % embed(divisor)
}) >= embed(0i32)
{}

machine guarded_integer_pattern(divisor: i32)
requires (match divisor {
    0 -> embed(0i32),
    _ -> |integer|::quotient(embed(7i32), embed(divisor))
}) >= embed(0i32)
{}

machine ordered_quotient_premise(divisor: i32)
requires divisor != 0
requires |integer|::quotient(embed(7i32), embed(divisor)) == 3
ensures |integer|::quotient(embed(7i32), embed(divisor)) == 3
{}

let nonzero(value: i32): |proof|::Strict<0> = embed(value) != 0;
machine named_nonzero_premise(divisor: i32)
requires nonzero(divisor)
ensures |integer|::quotient(embed(7i32), embed(divisor)) == |integer|::quotient(embed(7i32), embed(divisor))
{}

machine ordered_patterns(divisor: i32)
requires (match embed(divisor) {
    embed(0i32) -> embed(0i32),
    |integer|::quotient(embed(7i32), embed(divisor)) -> embed(0i32),
    _ -> embed(0i32)
}) == embed(0i32)
{}
"#;
    let output = run_single_file("math-div-migrated", source);
    assert!(
        output.status.success(),
        "expected Psi exit 0 for migrated quotient/remainder/rational suite, got: {output:?}\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn exact_rational_division_computational_bridges_and_generic_consumers_pass_in_psi() {
    let source = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/numeric/integer.omg;

machine exact_rationals(x: i)
requires x != 0i
ensures
    embed(7i) / 0.5 == 14,
    embed(6i) / 2 == 3,
    embed(7i) / (1 / 2 * 4) == 7 / 2,
    embed(x) / embed(x) == 1
{}

machine exact_div_bridge(a: i32, b: i32) -> i32
requires b != 0 && (a != -2147483648i32 || b != -1i32)
ensures embed(result) == |integer|::quotient(embed(a), embed(b))
{
    a / b
}

machine exact_rem_bridge(a: i32, b: i32) -> i32
requires b != 0 && (a != -2147483648i32 || b != -1i32)
ensures embed(result) == |integer|::remainder(embed(a), embed(b))
{
    a % b
}

machine unbounded_div_bridge(a: i, b: i) -> i
requires b != 0i
ensures embed(result) == |integer|::quotient(embed(a), embed(b))
{
    a / b
}

machine unsigned_wrapping_div_bridge(a: u8, b: u8) -> u8
requires b != 0u8
ensures embed(result) == |integer|::quotient(embed(a), embed(b))
{
    a /% b
}

machine signed_wrapping_rem_bridge(a: i8, b: i8) -> i8
requires b != 0i8
ensures embed(result) == |integer|::remainder(embed(a), embed(b))
{
    a %% b
}

machine unsigned_saturating_div_bridge(a: u8, b: u8) -> u8
requires b != 0u8
ensures embed(result) == |integer|::quotient(embed(a), embed(b))
{
    a /| b
}

machine trapping_div_bridge(a: i32, b: i32) -> i32
crashes? Trap
ensures b != 0, embed(result) == |integer|::quotient(embed(a), embed(b))
{
    a /! b
}

machine trapping_rem_bridge(a: i32, b: i32) -> i32
crashes? Trap
ensures b != 0, embed(result) == |integer|::remainder(embed(a), embed(b))
{
    a %! b
}

machine generic_half<T>(x: T) -> T
requires |integer|::is_integer::<T>() && !|integer|::is_fixed_width_integer::<T>()
ensures embed(result) == |integer|::quotient(embed(x), 2)
{
    x / (2 as T)
}

machine generic_math_bound<T>(x: T) -> T
requires |integer|::is_integer::<T>() && embed(x) >= 0 && embed(x) <= 8
ensures
    embed(result) == embed(x),
    embed(result) / 2 <= 4,
    |integer|::quotient(embed(result), 2) <= 4
{
    x
}

machine main() crashes? Trap {
    exact_rationals(5i);
    let q1: i32 = exact_div_bridge(-7i32, 2i32);
    let r1: i32 = exact_rem_bridge(-7i32, 2i32);
    let q2: i = unbounded_div_bridge(-7i, 2i);
    let w1: u8 = unsigned_wrapping_div_bridge(7u8, 2u8);
    let w2: i8 = signed_wrapping_rem_bridge(-128i8, -1i8);
    let s1: u8 = unsigned_saturating_div_bridge(7u8, 2u8);
    let t1: i32 = trapping_div_bridge(-7i32, 2i32);
    let t2: i32 = trapping_rem_bridge(-7i32, 2i32);
    let g1: i = generic_half::<i>(7i);
    let g2: u = generic_half::<u>(7u);
    let g3: i = generic_math_bound::<i>(8i);
    let g4: u = generic_math_bound::<u>(8u);
    let g5: i32 = generic_math_bound::<i32>(8i32);
    let w_min: i8 = (-128i8) /% (-1i8);
    let s_min: i8 = (-128i8) /| (-1i8);
    transition q1 == -3i32
        && r1 == -1i32
        && q2 == -3i
        && w1 == 3u8
        && w2 == 0i8
        && s1 == 3u8
        && t1 == -3i32
        && t2 == -1i32
        && g1 == 3i
        && g2 == 3u
        && g3 == 8i
        && g4 == 8u
        && g5 == 8i32
        && w_min == -128i8
        && s_min == 127i8
    {
        true -> ok(),
        false -> bad()
    }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    let output = run_single_file("math-div-bridges", source);
    assert!(
        output.status.success(),
        "expected Psi exit 0 for exact rational + bridge suite, got: {output:?}\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn mathematical_division_negative_twins_are_rejected() {
    let negatives = [
        (
            "rational_bound_fails_at_9",
            r#"
machine bad(value: i32)
requires value >= 0, value <= 9
ensures embed(value) / 2 <= 4
{}
"#,
        ),
        (
            "rational_7_div_2_not_equal_3",
            r#"
machine bad()
ensures embed(7i32) / 2 == 3
{}
"#,
        ),
        (
            "rational_7_div_anon_2_not_equal_3",
            r#"
machine bad()
ensures embed(7i32) / (1 / 2 * 4) == 3
{}
"#,
        ),
        (
            "implicit_rat_to_quotient_arg",
            r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/numeric/integer.omg;
machine bad()
ensures |integer|::quotient(embed(6i) / 2, 2) == 1
{}
"#,
        ),
        (
            "implicit_rat_to_modulo",
            r#"
machine bad()
ensures (embed(6i) / 2) % 2 == 1
{}
"#,
        ),
        (
            "zero_divisor_self_cancellation",
            r#"
machine bad(x: i32)
ensures embed(x) / embed(x) == 1
{}
"#,
        ),
        (
            "zero_divisor_times_zero_literal",
            r#"
machine bad(a: i32)
ensures (embed(a) / 0) * 0 == 0
{}
"#,
        ),
        (
            "zero_divisor_times_zero_symbolic",
            r#"
machine bad(a: i32, b: i32)
ensures (embed(a) / embed(b)) * 0 == 0
{}
"#,
        ),
        (
            "zero_divisor_self_justification",
            r#"
machine bad(d: i32)
requires embed(7i) / embed(d) == embed(7i) / embed(d)
{}
"#,
        ),
        (
            "zero_divisor_quotient_literal",
            r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/numeric/integer.omg;
machine bad(x: i32)
ensures |integer|::quotient(embed(x), 0) == 0
{}
"#,
        ),
        (
            "zero_divisor_remainder_literal",
            r#"
machine bad(x: i32)
ensures embed(x) % 0 == 0
{}
"#,
        ),
        (
            "unguarded_ordered_pattern",
            r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/numeric/integer.omg;
machine bad(divisor: i32)
requires (match embed(divisor) {
    embed(1i32) -> embed(0i32),
    |integer|::quotient(embed(7i32), embed(divisor)) -> embed(0i32),
    _ -> embed(0i32)
}) == embed(0i32)
{}
"#,
        ),
        (
            "user_lookalike_quotient_rejected",
            r#"
machine quotient(dividend: Int, divisor: Int) -> Int { dividend }
machine bad()
ensures quotient(embed(7i32), 2) == 3
{}
"#,
        ),
        (
            "computational_div_is_not_rational_div",
            r#"
machine bad(a: i32, b: i32) -> i32
requires a == 7 && b == 2
ensures embed(result) == embed(a) / embed(b)
{
    a / b
}
"#,
        ),
        (
            "signed_wrapping_div_not_quotient_at_min",
            r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/numeric/integer.omg;
machine bad(a: i8, b: i8) -> i8
requires b != 0i8
ensures embed(result) == |integer|::quotient(embed(a), embed(b))
{
    a /% b
}
"#,
        ),
        (
            "signed_saturating_div_not_quotient_at_min",
            r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/numeric/integer.omg;
machine bad(a: i8, b: i8) -> i8
requires b != 0i8
ensures embed(result) == |integer|::quotient(embed(a), embed(b))
{
    a /| b
}
"#,
        ),
        (
            "quotient_bounds_off_by_one",
            r#"
use {omega}/language/core/numeric/integer.omg;
machine bad(value: i32)
requires value >= 0, value <= 10
ensures |integer|::quotient(embed(value), 2) <= 4
{}
"#,
        ),
        (
            "remainder_bounds_off_by_one",
            r#"
machine bad(value: i32, divisor: i32)
requires divisor == 2
ensures embed(value) % embed(divisor) >= 0
{}
"#,
        ),
        (
            "remainder_window_off_by_one",
            r#"
machine bad(value: i32)
requires value >= 13, value <= 16
ensures embed(value) % 8 >= 5
{}
"#,
        ),
        (
            "quotient_called_at_runtime_rejected",
            r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/numeric/integer.omg;
machine bad() {
    let _x: Int = |integer|::quotient(embed(7i32), 2);
}
"#,
        ),
    ];

    for (label, source) in negatives {
        let output = check_single_file(&format!("math-div-neg-{label}"), source);
        assert!(
            !output.status.success(),
            "negative twin `{label}` must be rejected, but succeeded:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}
