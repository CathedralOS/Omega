// Support test module for `numerics::integer_carrier`: verifies decimal carrier
// spelling parsing, bit-length membership across arbitrary widths, and native scalar sizes.

use super::{FixedInteger, IntegerSign};
use bignum::BigInt;

#[test]
fn the_decimal_shorthand_is_a_sign_and_a_canonical_positive_width() {
    for (spelling, sign, width) in [
        ("u8", IntegerSign::Unsigned, 8),
        ("i64", IntegerSign::Signed, 64),
        ("u1", IntegerSign::Unsigned, 1),
        ("i257", IntegerSign::Signed, 257),
        ("u18446744073709551615", IntegerSign::Unsigned, u64::MAX),
    ] {
        let carrier = FixedInteger::from_decimal_spelling(spelling).unwrap();
        assert_eq!(carrier, FixedInteger::new(sign, width).unwrap());
        assert_eq!(carrier.to_string(), spelling);
    }
    for spelling in [
        "u",
        "i",
        "u0",
        "i0",
        "u08",
        "u+8",
        "u8 ",
        "U8",
        "u18446744073709551616",
        "f32",
        "bool",
        "",
    ] {
        assert_eq!(FixedInteger::from_decimal_spelling(spelling), None);
    }
    assert_eq!(FixedInteger::new(IntegerSign::Unsigned, 0), None);
    assert_eq!(
        FixedInteger::unsigned(32),
        FixedInteger::from_decimal_spelling("u32").unwrap()
    );
    assert_ne!(FixedInteger::unsigned(32), FixedInteger::signed(32));
}

#[test]
fn membership_agrees_with_the_endpoints_at_every_small_width() {
    for width in 1..=12_u64 {
        for carrier in [FixedInteger::unsigned(width), FixedInteger::signed(width)] {
            let (least, greatest) = carrier.bounds_i128().unwrap();
            let expected = if carrier.is_signed() {
                (-(1_i128 << (width - 1)), (1_i128 << (width - 1)) - 1)
            } else {
                (0, (1_i128 << width) - 1)
            };
            assert_eq!((least, greatest), expected);
            for value in (least - 2)..=(greatest + 2) {
                assert_eq!(
                    carrier.admits(&BigInt::from_i128(value)),
                    (least..=greatest).contains(&value),
                    "{carrier} {value}"
                );
            }
        }
    }
}

#[test]
fn wide_carriers_answer_membership_without_host_endpoints() {
    assert_eq!(
        FixedInteger::signed(128).bounds_i128(),
        Some((i128::MIN, i128::MAX))
    );
    assert_eq!(
        FixedInteger::unsigned(127).bounds_i128(),
        Some((0, i128::MAX))
    );
    assert_eq!(FixedInteger::unsigned(128).bounds_i128(), None);
    assert_eq!(FixedInteger::signed(129).bounds_i128(), None);

    let wide = FixedInteger::unsigned(257);
    let top = BigInt::from_u64(1).shl_bits(257);
    assert!(wide.admits(&top.sub(&BigInt::from_u64(1))));
    assert!(!wide.admits(&top));
    let signed = FixedInteger::signed(257);
    let half = BigInt::from_u64(1).shl_bits(256);
    assert!(signed.admits(&half.negate()));
    assert!(!signed.admits(&half));
    assert!(!signed.admits(&half.negate().sub(&BigInt::from_u64(1))));
    assert!(FixedInteger::unsigned(u64::MAX).admits(&top));
}

#[test]
fn only_whole_power_of_two_byte_widths_have_a_native_scalar_today() {
    assert_eq!(FixedInteger::unsigned(8).native_scalar_bytes(), Some(1));
    assert_eq!(FixedInteger::signed(64).native_scalar_bytes(), Some(8));
    for width in [1, 13, 24, 65, 128, 257] {
        assert_eq!(FixedInteger::unsigned(width).native_scalar_bytes(), None);
    }
}
