// Tests saturating arithmetic bounds on partial fixed-width integers and confirms
// that saturating division (`/|`) still requires a proved nonzero divisor.

use super::program;

#[test]
fn fixed_width_saturation_preserves_both_integer_bounds() {
    program::assert_silent_return(include_str!(
        "../../../fixtures/numbers/run/word_saturation/main.omg"
    ));
}

#[test]
fn saturating_division_requires_a_nonzero_divisor() {
    let (output, report) = program::invoke(
        "machine quotient(x: i13, y: i13) -> i13 { (x /| y) }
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
