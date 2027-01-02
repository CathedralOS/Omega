// We verify named mathematical integer quotient/remainder (`|integer|::quotient`,
// `|integer|::remainder`, `%`), bounded-remainder contract checks, and computational division
// bridges (`wiki/spec/proofs/contracts.md#total-arithmetic`).

use std::path::Path;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

#[path = "../../../support/project.rs"]
mod project;

#[test]
fn bounded_remainder_preserves_the_carrier_in_machine_and_boundary_contracts() {
    let source = r#"
machine aligned(width: u64) requires width % 4u64 == 0u64 {}
machine main() { aligned(8u64); }
"#;
    let boundary = r#"
public boundary trait Transfer {
    machine copy(source: @[u8], target: @mutable [u8]) -> bool8
    requires source.length == target.length && source.length % 4u64 == 0u64
    terminates? reaches none;
}
machine copy_span(source: @[u8], target: @mutable [u8]) -> bool8
requires source.length == target.length && source.length % 4u64 == 0u64
terminates? reaches none {
    Transfer::copy(source, target)
}
machine main() {}
"#;
    for (valid, invalid) in [
        (source, source.replace("8u64", "9u64")),
        (boundary, boundary.replacen("0u64", "1u64", 1)),
    ] {
        let (accepted, report) = project::check(
            "bounded-remainder",
            &[("main.omg", valid)],
            &["--check", "main.omg"],
        );
        assert!(accepted, "{report}");
        let (accepted, report) = project::check(
            "unaligned",
            &[("main.omg", &invalid)],
            &["--check", "main.omg"],
        );
        assert!(
            !accepted && report.contains("cannot prove requires"),
            "{report}"
        );
    }
}

#[test]
fn bounded_remainder_proves_ranges_only_with_sufficient_dividend_bounds() {
    for (carrier, contract, expected) in [
        ("u64", "ensures value % 2 >= 0 && value % 2 <= 1", true),
        ("u64", "ensures value % 3 >= 0 && value % 3 <= 1", false),
        ("u64", "ensures value % 2u64 < 2u64", true),
        ("u64", "ensures value % 2u64 < 1u64", false),
        (
            "i64",
            "requires value >= 0i64 ensures value % 2i64 >= 0i64 && value % 2i64 <= 1i64",
            true,
        ),
        (
            "i64",
            "ensures value % 2i64 >= 0i64 && value % 2i64 <= 1i64",
            false,
        ),
    ] {
        let source =
            format!("machine bounded(value: {carrier}) {contract} {{}}\nmachine main() {{}}");
        let (accepted, report) = project::check(
            "remainder-bounds",
            &[("main.omg", &source)],
            &["--check", "main.omg"],
        );
        assert_eq!(accepted, expected, "{contract}: {report}");
        if !expected {
            assert!(report.contains("cannot prove ensures"), "{report}");
        }
    }
}

#[test]
fn bounded_remainder_requires_a_defined_quotient_under_the_selected_policy() {
    for (condition, defined) in [
        ("width % 0i32 == 0i32", false),
        ("width % -1i32 == 0i32", false),
        ("width %% -1i32 == 0i32", true),
        ("width %| -1i32 == 0i32", true),
    ] {
        let source = format!(
            "machine aligned(width: i32) requires {condition} {{}}\n\
             machine main() {{ aligned(-2147483648i32); }}"
        );
        let (accepted, report) = project::check(
            "remainder-policy",
            &[("main.omg", &source)],
            &["--check", "main.omg"],
        );
        assert_eq!(accepted, defined, "{condition}: {report}");
        if !defined {
            assert!(
                report.contains("contract arithmetic is not proved total"),
                "{report}"
            );
        }
    }
}

static NEXT_DIR_ID: AtomicU64 = AtomicU64::new(0);

fn run_omega(source: &str) -> Output {
    let directory = std::env::temp_dir().join(format!(
        "omega-integer-quotient-remainder-{}-{}",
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
fn integer_quotient_remainder_and_computational_bridges_run_in_psi() {
    let source = r#"
use {omega}/language/core/numeric/integer.omg;

machine signs()
ensures
    |integer|::quotient(embed(-7i32), 2) == -3,
    |integer|::quotient(embed(7i32), -2) == -3,
    |integer|::quotient(embed(-7i32), -2) == 3,
    |integer|::quotient(embed(7i32), 2) == 3,
    |integer|::remainder(embed(-7i32), 2) == -1,
    |integer|::remainder(embed(7i32), -2) == 1,
    |integer|::remainder(embed(-7i32), -2) == -1,
    |integer|::remainder(embed(7i32), 2) == 1,
    embed(-7i32) % 2 == -1,
    embed(7i32) % -2 == 1,
    embed(-7i32) % -2 == -1,
    embed(7i32) % 2 == 1,
    |integer|::quotient(embed(18446744073709551615u64) + 1, 2) == 9223372036854775808,
    (embed(18446744073709551615u64) + 2) % 2 == 1
{}

machine anonymous_operands()
ensures
    |integer|::quotient(embed(7i32), 1 + 1) == 3,
    embed(7i32) % (1 + 1) == 1,
    |integer|::quotient(5 + 2, embed(2i32)) == 3,
    |integer|::quotient(embed(7i32), 1 / 2 * 4) == 3,
    embed(7i32) % (1.5 + 0.5) == 1
{}

machine unbounded_wide()
ensures
    |integer|::quotient((embed(18446744073709551615u64) + 1) * (embed(18446744073709551615u64) + 1) * 2 + 1, 2)
        == (embed(18446744073709551615u64) + 1) * (embed(18446744073709551615u64) + 1),
    ((embed(18446744073709551615u64) + 1) * (embed(18446744073709551615u64) + 1) * 2 + 1) % 2 == 1
{}

machine nonzero_divisor(divisor: i32)
requires divisor != 0
ensures
    |integer|::quotient(embed(7i32), embed(divisor)) == |integer|::quotient(embed(7i32), embed(divisor)),
    |integer|::remainder(embed(7i32), embed(divisor)) == |integer|::remainder(embed(7i32), embed(divisor)),
    embed(7i32) % embed(divisor) == embed(7i32) % embed(divisor)
{}

machine positive_divisor(divisor: i32)
requires embed(divisor) > 0
ensures |integer|::quotient(embed(7i32), embed(divisor)) == |integer|::quotient(embed(7i32), embed(divisor))
{}

machine negative_divisor(divisor: i32)
requires divisor < 0
ensures embed(7i32) % embed(divisor) == embed(7i32) % embed(divisor)
{}

machine ordered_quotient_premise(divisor: i32)
requires divisor != 0
requires |integer|::quotient(embed(7i32), embed(divisor)) == 3
ensures |integer|::quotient(embed(7i32), embed(divisor)) == 3
{}

machine bridge_exact_i32(a: i32, b: i32) -> i32
requires b != 0i32, a > -2147483648i32 || b != -1i32
ensures
    embed(result) == |integer|::quotient(embed(a), embed(b)),
    embed(a / b) == |integer|::quotient(embed(a), embed(b)),
    embed(a % b) == |integer|::remainder(embed(a), embed(b))
{
    a / b
}

machine bridge_exact_u32(a: u32, b: u32) -> u32
requires b != 0u32
ensures
    embed(result) == |integer|::quotient(embed(a), embed(b)),
    embed(a /% b) == |integer|::quotient(embed(a), embed(b)),
    embed(a /| b) == |integer|::quotient(embed(a), embed(b)),
    embed(a %% b) == |integer|::remainder(embed(a), embed(b)),
    embed(a %| b) == |integer|::remainder(embed(a), embed(b))
{
    a / b
}

machine bridge_unbounded_i(a: i, b: i) -> i
requires b != 0i
ensures
    embed(result) == |integer|::quotient(embed(a), embed(b)),
    embed(a % b) == |integer|::remainder(embed(a), embed(b))
{
    a / b
}

machine assert_true(ok: bool8)
requires ok
{}

machine main() {
    signs();
    anonymous_operands();
    unbounded_wide();
    nonzero_divisor(2i32);
    positive_divisor(2i32);
    negative_divisor(-2i32);
    ordered_quotient_premise(2i32);
    let q1: i32 = bridge_exact_i32(-7i32, 2i32);
    let q2: u32 = bridge_exact_u32(7u32, 2u32);
    let q3: i = bridge_unbounded_i(-7i, 2i);
    assert_true(q1 == -3i32 && q2 == 3u32 && q3 == -3i);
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
fn integer_quotient_remainder_rejects_zero_divisors_and_unproved_premises() {
    let cases = [
        (
            "literal zero divisor in quotient",
            r#"
use {omega}/language/core/numeric/integer.omg;
machine bad()
ensures |integer|::quotient(embed(7i32), 0) == 0
{}
machine main() { bad(); }
"#,
        ),
        (
            "literal zero divisor hidden by multiply by zero",
            r#"
use {omega}/language/core/numeric/integer.omg;
machine bad()
ensures |integer|::quotient(embed(7i32), 0) * 0 == 0
{}
machine main() { bad(); }
"#,
        ),
        (
            "literal zero divisor in mathematical modulo",
            r#"
machine bad()
ensures embed(7i32) % 0 == 0
{}
machine main() { bad(); }
"#,
        ),
        (
            "symbolic divisor without nonzero premise in quotient",
            r#"
use {omega}/language/core/numeric/integer.omg;
public machine bad(divisor: i32)
ensures |integer|::quotient(embed(7i32), embed(divisor)) == |integer|::quotient(embed(7i32), embed(divisor))
{}
machine main() { bad(2i32); }
"#,
        ),
        (
            "symbolic divisor without nonzero premise in modulo",
            r#"
public machine bad(divisor: i32)
ensures embed(7i32) % embed(divisor) == embed(7i32) % embed(divisor)
{}
machine main() { bad(2i32); }
"#,
        ),
        (
            "wrong sign on negative quotient",
            r#"
use {omega}/language/core/numeric/integer.omg;
machine bad()
ensures |integer|::quotient(embed(-7i32), 2) == -4
{}
machine main() { bad(); }
"#,
        ),
        (
            "wrong sign on negative remainder",
            r#"
use {omega}/language/core/numeric/integer.omg;
machine bad()
ensures |integer|::remainder(embed(-7i32), 2) == 1
{}
machine main() { bad(); }
"#,
        ),
        (
            "user-defined quotient is not trusted as core integer::quotient",
            r#"
machine quotient(a: i32, b: i32) -> i32 { a }
machine bad()
ensures embed(quotient(7i32, 2i32)) == 3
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
