// Tests widening and range-checked narrowing across partial fixed-width integers,
// ensuring unproved narrowing conversions are refused.

use super::program;

#[test]
fn widening_and_range_checked_narrowing_preserve_partial_word_values() {
    program::assert_silent_return(include_str!(
        "../../../fixtures/numbers/run/word_integer_conversions/main.omg"
    ));
}

#[test]
fn narrowing_still_requires_a_representable_value() {
    let (output, report) = program::invoke(
        "machine convert(x: i24) -> i13 { x as i13 }
         machine main() crashes? Trap {
             match convert(4096i24) == 0i13 { true -> {}, false -> { crash Trap; }, };
         }",
        &["--check"],
    );
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("not provably representable"), "{report}");
    assert!(report.contains("i13"), "{report}");
}
