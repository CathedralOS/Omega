// Category 5: Integer overflow disguised inside casts, `Wrapping`/`Trapping`
// mixes, shifts, division, and subtraction.

use super::{assert_all_evil_rejected, assert_all_legal_twins};

#[test]
fn evil_integer_overflow_arithmetic_and_casts() {
    assert_all_evil_rejected(&[
        (
            "unchecked_u8_add_overflow",
            "machine attack(a: u8, b: u8) -> u8 { a + b }\nmachine main() { let _: u8 = attack(200u8, 100u8); }",
        ),
        (
            "unchecked_u64_sub_underflow",
            "machine attack(a: u64, b: u64) -> u64 { a - b }\nmachine main() { let _: u64 = attack(0u64, 1u64); }",
        ),
        (
            "unchecked_i8_sub_underflow",
            "machine attack(a: i8) -> i8 { a - 1i8 }\nmachine main() { let _: i8 = attack(-128i8); }",
        ),
        (
            "unchecked_u8_mul_overflow",
            "machine attack(a: u8, b: u8) -> u8 requires a <= 20u8 requires b <= 20u8 { a * b }\nmachine main() { let _: u8 = attack(20u8, 20u8); }",
        ),
        (
            "narrowing_cast_u64_to_u8_unguarded",
            "machine attack(x: u64) -> u8 { x as u8 }\nmachine main() { let _: u8 = attack(300u64); }",
        ),
        (
            "narrowing_cast_u64_to_u8_off_by_one",
            "machine attack(x: u64) -> u8 requires x <= 256u64 { x as u8 }\nmachine main() { let _: u8 = attack(256u64); }",
        ),
        (
            "signed_to_unsigned_cast_negative_possible",
            "machine attack(x: i32) -> u32 { x as u32 }\nmachine main() { let _: u32 = attack(-1i32); }",
        ),
        (
            "unsigned_to_signed_cast_high_bit_possible",
            "machine attack(x: u8) -> i8 requires x <= 128u8 { x as i8 }\nmachine main() { let _: i8 = attack(128u8); }",
        ),
    ]);
}

#[test]
fn evil_integer_overflow_wrapping_trapping_shifts_and_div() {
    assert_all_evil_rejected(&[
        (
            "wrapping_add_hides_zero_before_division",
            "machine attack(x: u8) -> u8 requires x > 0u8 { let y: u8 = x +% 1u8; 10u8 / y }\nmachine main() { let _: u8 = attack(255u8); }",
        ),
        (
            "wrapping_sub_hides_overflow_before_add",
            "machine attack(x: u8) -> u8 requires x > 0u8 { let y: u8 = x -% 2u8; y + 1u8 }\nmachine main() { let _: u8 = attack(1u8); }",
        ),
        (
            "trapping_add_without_crashes_trap",
            "machine attack(a: u8, b: u8) -> u8 { a +! b }\nmachine main() { let _: u8 = attack(200u8, 100u8); }",
        ),
        (
            "shift_left_count_ge_width",
            "machine attack(x: u8, shift: u8) -> u8 requires shift <= 8u8 { x << shift }\nmachine main() { let _: u8 = attack(1u8, 8u8); }",
        ),
        (
            "signed_min_div_neg_one_overflow",
            "machine attack(a: i8, b: i8) -> i8 requires b != 0i8 { a / b }\nmachine main() { let _: i8 = attack(-128i8, -1i8); }",
        ),
        (
            "chained_cast_underflow_before_narrowing",
            "machine attack(x: u8) -> u8 { let widened: i16 = x as i16; let decremented: i16 = widened - 1i16; decremented as u8 }\nmachine main() { let _: u8 = attack(0u8); }",
        ),
    ]);
}

#[test]
fn legal_integer_overflow_twins_match_psi_and_native() {
    assert_all_legal_twins(&[
        (
            "legal_guarded_u8_add_and_narrowing_cast",
            "machine safe_add_cast(x: u64) -> u8 requires x <= 200u64 { let small: u8 = x as u8; small + 55u8 }\nmachine main() crashes? Trap { match safe_add_cast(200u64) == 255u8 { true -> {}, false -> { crash Trap; }, }; }",
        ),
        (
            "legal_guarded_wrapping_nonzero_division",
            "machine safe_div(x: u8) -> u8 { let y: u8 = x +% 1u8; transition y > 0u8 { true -> 10u8 / y, false -> 0u8, } }\nmachine main() crashes? Trap { match safe_div(4u8) == 2u8 && safe_div(255u8) == 0u8 { true -> {}, false -> { crash Trap; }, }; }",
        ),
        (
            "legal_guarded_i8_div_excluding_min_neg_one",
            "machine safe_i8_div(a: i8, b: i8) -> i8 requires b > 0i8 { a / b }\nmachine main() crashes? Trap { match safe_i8_div(-128i8, 2i8) == -64i8 && safe_i8_div(10i8, 2i8) == 5i8 { true -> {}, false -> { crash Trap; }, }; }",
        ),
    ]);
}
