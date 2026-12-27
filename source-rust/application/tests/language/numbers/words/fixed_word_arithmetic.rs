// Tests signed and unsigned partial-width word arithmetic and confirms that
// wrapping division (`/%`) still requires a proved nonzero divisor.

use super::program;

#[test]
fn partial_word_operations_keep_their_signed_and_unsigned_results() {
    program::assert_silent_return(include_str!(
        "../../../fixtures/numbers/run/fixed_word_arithmetic/main.omg"
    ));
}

#[test]
fn a_wrapping_quotient_still_requires_a_nonzero_divisor() {
    let (output, report) = program::invoke(
        "machine quotient(x: i13, y: i13) -> i13 { (x /% y) }
         machine main() crashes? Trap {
             match quotient(4i13, 0i13) == 2i13 { true -> {}, false -> { crash Trap; }, };
         }",
        &["--check"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot prove operation safety in machine `quotient`"),
        "{report}"
    );
}
