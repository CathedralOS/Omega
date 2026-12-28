// We verify exact mathematical division `/` returning `Rat`
// (`wiki/spec/language/numeric_values.md#mathematical-division`), rejecting truncation, unguarded
// zero divisors, and implicit rational-to-integer narrowing.

use std::path::Path;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_DIR_ID: AtomicU64 = AtomicU64::new(0);

fn run_omega(source: &str) -> Output {
    let directory = std::env::temp_dir().join(format!(
        "omega-exact-math-div-{}-{}",
        std::process::id(),
        NEXT_DIR_ID.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&directory).expect("create temp dir");
    let main_path = directory.join("main.omg");
    std::fs::write(&main_path, source).expect("write main.omg");
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "run",
            main_path.to_str().expect("utf-8 path"),
            "--target",
            "linux_x86_64",
        ])
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .output()
        .expect("run omega");
    let _ = std::fs::remove_dir_all(&directory);
    output
}

#[test]
fn exact_mathematical_division_and_rational_comparisons_run_in_psi() {
    let source = r#"
machine exact_closed_rationals()
ensures
    embed(7i32) / 2 == 7 / 2,
    embed(7i32) / 2 == 3.5,
    embed(6i32) / 2 == 3,
    embed(7i32) / 0.5 == 14,
    embed(7i32) / (1 / 2 * 4) == 7 / 2,
    embed(-7i32) / 2 == -3.5,
    embed(7i32) / -2 == -3.5,
    embed(-7i32) / -2 == 3.5,
    7 / 2 == 3.5,
    embed(7i) / 0.5 == 14,
    embed(6u) / 2 == 3
{}

machine exact_rational_bounds(value: i32)
requires value >= 0i32, value <= 9i32
ensures
    embed(value) / 2 >= 0,
    embed(value) / 2 <= 4.5,
    embed(value) / 2 <= 9 / 2
{}

machine exact_wide_rational()
ensures
    ((embed(18446744073709551615u64) + 1) * (embed(18446744073709551615u64) + 1) * 2 + 1) / 2
        == (embed(18446744073709551615u64) + 1) * (embed(18446744073709551615u64) + 1) + 1 / 2
{}

machine exact_symbolic_divisors(divisor: i32)
requires divisor != 0i32
ensures
    embed(7i32) / embed(divisor) == embed(7i32) / embed(divisor)
{}

machine exact_positive_divisor(divisor: i32)
requires embed(divisor) > 0
ensures
    embed(7i32) / embed(divisor) == embed(7i32) / embed(divisor)
{}

machine main() {
    exact_closed_rationals();
    exact_rational_bounds(7i32);
    exact_wide_rational();
    exact_symbolic_divisors(2i32);
    exact_positive_divisor(2i32);
}
"#;
    let output = run_omega(source);
    assert!(
        output.status.success(),
        "expected Psi exit 0\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn exact_mathematical_division_rejects_truncation_zero_divisors_and_implicit_narrowing() {
    let cases = [
        (
            "embed(7i32) / 2 is rational 7/2, not integer 3",
            r#"
machine bad()
ensures embed(7i32) / 2 == 3
{}
machine main() { bad(); }
"#,
        ),
        (
            "embed(7i32) / (1 / 2 * 4) is rational 7/2, not integer 3",
            r#"
machine bad()
ensures embed(7i32) / (1 / 2 * 4) == 3
{}
machine main() { bad(); }
"#,
        ),
        (
            "embed(value) / 2 <= 4 is false at value == 9 (9/2 = 4.5)",
            r#"
public machine bad(value: i32)
requires value >= 0i32, value <= 9i32
ensures embed(value) / 2 <= 4
{}
machine main() { bad(7i32); }
"#,
        ),
        (
            "wide rational (2*A + 1) / 2 != A",
            r#"
machine bad()
ensures
    ((embed(18446744073709551615u64) + 1) * (embed(18446744073709551615u64) + 1) * 2 + 1) / 2
        == (embed(18446744073709551615u64) + 1) * (embed(18446744073709551615u64) + 1)
{}
machine main() { bad(); }
"#,
        ),
        (
            "literal zero divisor in mathematical division",
            r#"
machine bad()
ensures embed(7i32) / 0 == 0
{}
machine main() { bad(); }
"#,
        ),
        (
            "literal zero divisor hidden by multiply by zero",
            r#"
machine bad()
ensures (embed(7i32) / 0) * 0 == 0
{}
machine main() { bad(); }
"#,
        ),
        (
            "decimal zero divisor in mathematical division",
            r#"
machine bad()
ensures embed(7i32) / 0.0 == 0
{}
machine main() { bad(); }
"#,
        ),
        (
            "symbolic divisor without nonzero premise",
            r#"
public machine bad(divisor: i32)
ensures embed(7i32) / embed(divisor) == embed(7i32) / embed(divisor)
{}
machine main() { bad(2i32); }
"#,
        ),
        (
            "implicit typed-rational narrowing into integer::quotient",
            r#"
use {omega}/language/core/numeric/integer.omg;
machine bad()
ensures |integer|::quotient(embed(6i32) / 2, 1) == 3
{}
machine main() { bad(); }
"#,
        ),
        (
            "implicit typed-rational narrowing into mathematical modulo",
            r#"
machine bad()
ensures (embed(6i32) / 2) % 2 == 1
{}
machine main() { bad(); }
"#,
        ),
    ];

    for (label, source) in cases {
        let output = run_omega(source);
        assert!(
            !output.status.success(),
            "negative case `{label}` unexpectedly succeeded\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}
