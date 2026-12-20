// Unit tests for integer carrier suffix landing and retired float suffixes in `literals/numbers.rs`.

use crate::literals::numbers::{FloatLiteralKind, validate_float_literal};

// A literal suffix is a carrier's own spelling, read as a sign and a width in
// every radix. A spelling that names no admitted carrier is refused instead of
// being read as digits.
#[test]
fn an_integer_suffix_lands_the_literal_in_the_carrier_it_spells() {
    use crate::literals::numbers::{
        IntegerLiteralKind, LandedIntegerType, NumericBase, parse_integer_literal,
    };
    use numerics::integer_carrier::{FixedInteger, IntegerSign};
    let parse_suffixed_integer = |literal_text: &str, base| {
        parse_integer_literal(
            literal_text,
            IntegerLiteralKind {
                base,
                empty_digits: false,
                has_suffix: true,
            },
        )
    };
    for (literal_text, base, expected_value, expected_carrier) in [
        ("7u8", NumericBase::Decimal, 7, FixedInteger::unsigned(8)),
        (
            "300i16",
            NumericBase::Decimal,
            300,
            FixedInteger::signed(16),
        ),
        (
            "0xffu32",
            NumericBase::Hexadecimal,
            255,
            FixedInteger::unsigned(32),
        ),
        ("0b101i64", NumericBase::Binary, 5, FixedInteger::signed(64)),
        // Any width is a suffix; whether the value fits is typing's question.
        (
            "0Xf_F_u13",
            NumericBase::Hexadecimal,
            255,
            FixedInteger::unsigned(13),
        ),
        ("0o7_7i8", NumericBase::Octal, 63, FixedInteger::signed(8)),
        ("7u13", NumericBase::Decimal, 7, FixedInteger::unsigned(13)),
        ("7i1", NumericBase::Decimal, 7, FixedInteger::signed(1)),
        (
            "0x1fu257",
            NumericBase::Hexadecimal,
            31,
            FixedInteger::unsigned(257),
        ),
    ] {
        let literal = parse_suffixed_integer(literal_text, base).unwrap();
        assert_eq!(literal.value_i64(), Some(expected_value), "{literal_text}");
        assert_eq!(
            literal.landing().map(|landing| landing.landed_type),
            Some(LandedIntegerType::Fixed(expected_carrier)),
            "{literal_text}"
        );
    }
    for (literal_text, sign) in [("7u", IntegerSign::Unsigned), ("7i", IntegerSign::Signed)] {
        let literal = parse_suffixed_integer(literal_text, NumericBase::Decimal).unwrap();
        assert_eq!(
            literal.landing().unwrap().landed_type,
            LandedIntegerType::Unbounded(sign)
        );
    }
    assert_eq!(
        parse_suffixed_integer("0x11u8", NumericBase::Binary).unwrap_err(),
        "invalid integer literal"
    );
    // `usize`, `isize` and the proof sorts are not carrier spellings, so their
    // suffixes are refused rather than read as an unsuffixed literal.
    for literal_text in [
        "42u8u16",
        "42prefixi",
        "42address",
        "42q8u",
        "7u0",
        "7i0",
        "7q8",
        "7u08",
        "7usize",
        "7isize",
        "7nat",
        "7Nat",
    ] {
        assert_eq!(
            parse_suffixed_integer(literal_text, NumericBase::Decimal).unwrap_err(),
            "unknown integer literal suffix",
            "{literal_text}"
        );
    }
    assert_eq!(
        parse_suffixed_integer("0xDEADu8i16", NumericBase::Hexadecimal).unwrap_err(),
        "unknown integer literal suffix"
    );
}

#[test]
fn real_float_suffix_is_retired_with_a_directed_diagnostic() {
    let error = validate_float_literal(
        "3.0real",
        FloatLiteralKind {
            has_suffix: true,
            ..FloatLiteralKind::default()
        },
    )
    .expect_err("Real is an ordinary core carrier, not a literal landing");

    assert!(error.contains("`real` literal suffix is retired"));
}
