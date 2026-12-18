// We verify unbounded computational integers `i` and `u` across arithmetic, conversions,
// comparisons, and constants
// (`wiki/spec/language/numeric_values.md#unbounded-computational-integers`), rejecting underflow,
// mixed signs, unproved narrowing, and word-only bit operations.

#[path = "../../../support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;

fn run_single_file(name: &str, source: &str) -> std::process::Output {
    let scratch = TemporaryDirectory::create(name, false).unwrap();
    let main_path = scratch.path().join("main.omg");
    std::fs::write(&main_path, source).unwrap();
    project::omega(scratch.path(), &["run", "main.omg"])
}

#[test]
fn unbounded_i_and_u_arithmetic_conversions_comparisons_and_constants_run_in_psi() {
    let source = r#"
const A: i = 7i;
const B: i = (7i / 2i) * 2i;
const C: u = 10u - 3u;
const D: i = ((5 / 2) * 2) as i;

machine check_signed(a: i, b: i) -> i
requires a == 7i && b == 2i
ensures result == 6i
{
    (a / b) * b
}

machine check_unsigned(a: u, b: u) -> u
requires b <= a
{
    a - b
}

machine narrow_proved(x: i) -> i32
requires -100i <= x && x <= 100i
{
    x as i32
}

machine main() crashes? Trap {
    let s: i = check_signed(A, 2i);
    let d: u = check_unsigned(10u, 3u);
    let neg_q: i = (-7i) / 2i;
    let neg_r: i = (-7i) % 2i;
    let sub_u: i = (0u as i) - (1u as i);
    let big: i = 1000000000000000000000000000000000000000i;
    let big2: i = big + 1i;
    let neg_big: i = -1000000000000000000000000000000000000000i;
    let u_from_i: u = s as u;
    let narrowed: i32 = narrow_proved(s);
    transition s == B
        && d == C
        && D == 5i
        && neg_q == -3i
        && neg_r == -1i
        && sub_u == -1i
        && big2 > big
        && big > 1u64
        && neg_big < -1i64
        && u_from_i == 6u32
        && narrowed == 6i32
        && -1i < 0u
    {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    let output = run_single_file("unbounded-int-pos", source);
    assert!(
        output.status.success(),
        "expected Psi exit 0 for unbounded i/u program, got: {output:?}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn unbounded_i_and_u_reject_invalid_arithmetic_casts_landing_and_word_ops() {
    let negatives = [
        (
            "unsigned_underflow",
            "machine main() { let _x: u = 0u - 1u; }",
        ),
        (
            "negative_to_unsigned_cast",
            "machine main() { let x: i = -1i; let _y: u = x as u; }",
        ),
        (
            "division_by_zero",
            "machine main() { let _x: i = 7i / 0i; }",
        ),
        (
            "unacknowledged_fractional_landing",
            "machine main() { let _x: i = (5 / 2) * 2; }",
        ),
        (
            "nonintegral_cast_to_i",
            "machine main() { let _x: i = (5 / 2) as i; }",
        ),
        (
            "mixed_i_u_addition",
            "machine main() { let _x: i = 7i + 2u; }",
        ),
        (
            "typed_suffix_not_reinterpreted_as_i32",
            "machine main() { let _x: i32 = 7i; }",
        ),
        (
            "unproved_narrowing_from_i_to_i32",
            "public machine narrow(x: i) -> i32 { x as i32 }\nmachine main() { let _y: i32 = narrow(7i); }",
        ),
        (
            "out_of_range_i_to_i32_cast",
            "machine main() { let x: i = 3000000000i; let _y: i32 = x as i32; }",
        ),
        (
            "unbounded_bitwise_and",
            "machine main() { let _x: i = 7i & 3i; }",
        ),
        (
            "unbounded_shift_left",
            "machine main() { let _x: i = 7i << 1u8; }",
        ),
    ];

    for (label, source) in negatives {
        let output = run_single_file(&format!("unbounded-int-neg-{label}"), source);
        assert!(
            !output.status.success(),
            "negative twin `{label}` must be rejected, but succeeded:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}
