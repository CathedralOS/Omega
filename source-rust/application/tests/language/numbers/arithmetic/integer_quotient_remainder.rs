//! End-to-end checks for named mathematical integer quotient/remainder
//! (`|integer|::quotient`, `|integer|::remainder`, mathematical `%`) and
//! checked computational division/remainder bridges (`contracts.md#total-arithmetic`,
//! `wiki/drafts/designs/computational_and_mathematical_integers.md`).

use std::path::Path;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_DIR_ID: AtomicU64 = AtomicU64::new(0);

fn run_omega(source: &str) -> Output {
    let dir = std::env::temp_dir().join(format!(
        "omega-integer-quotient-remainder-{}-{}",
        std::process::id(),
        NEXT_DIR_ID.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let main_path = dir.join("main.omg");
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
    let _ = std::fs::remove_dir_all(&dir);
    output
}

#[test]
fn integer_quotient_remainder_and_computational_bridges_run_in_psi() {
    let source = r#"
use {omega}/language/core/integer/integer.omg;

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

machine assert_true(ok: bool)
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
use {omega}/language/core/integer/integer.omg;
machine bad()
ensures |integer|::quotient(embed(7i32), 0) == 0
{}
machine main() { bad(); }
"#,
        ),
        (
            "literal zero divisor hidden by multiply by zero",
            r#"
use {omega}/language/core/integer/integer.omg;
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
use {omega}/language/core/integer/integer.omg;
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
use {omega}/language/core/integer/integer.omg;
machine bad()
ensures |integer|::quotient(embed(-7i32), 2) == -4
{}
machine main() { bad(); }
"#,
        ),
        (
            "wrong sign on negative remainder",
            r#"
use {omega}/language/core/integer/integer.omg;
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
