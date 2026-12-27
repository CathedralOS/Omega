// Category 5: Integer overflow disguised inside casts, `Wrapping`/`Trapping`
// mixes, shifts, division, and subtraction.

use super::{assert_evil_rejected, assert_legal_twin};

#[test]
fn evil_integer_overflow_arithmetic_and_casts() {
    // 65. Unchecked `u8` addition overflow
    assert_evil_rejected(
        "unchecked_u8_add_overflow",
        r"machine attack(a: u8, b: u8) -> u8 { a + b }
machine main() { let _: u8 = attack(200u8, 100u8); }",
    );

    // 66. Unchecked `u64` subtraction underflow
    assert_evil_rejected(
        "unchecked_u64_sub_underflow",
        r"machine attack(a: u64, b: u64) -> u64 { a - b }
machine main() { let _: u64 = attack(0u64, 1u64); }",
    );

    // 67. Unchecked `i8` signed subtraction underflow (`-128 - 1`)
    assert_evil_rejected(
        "unchecked_i8_sub_underflow",
        r"machine attack(a: i8) -> i8 { a - 1i8 }
machine main() { let _: i8 = attack(-128i8); }",
    );

    // 68. Unchecked `u8` multiplication overflow (`20 * 20 = 400 > 255`)
    assert_evil_rejected(
        "unchecked_u8_mul_overflow",
        r"machine attack(a: u8, b: u8) -> u8
requires a <= 20u8
requires b <= 20u8
{
    a * b
}
machine main() { let _: u8 = attack(20u8, 20u8); }",
    );

    // 69. Unguarded narrowing cast `u64 -> u8`
    assert_evil_rejected(
        "narrowing_cast_u64_to_u8_unguarded",
        r"machine attack(x: u64) -> u8 { x as u8 }
machine main() { let _: u8 = attack(300u64); }",
    );

    // 70. Off-by-one narrowing cast `u64 -> u8` (`x <= 256u64`)
    assert_evil_rejected(
        "narrowing_cast_u64_to_u8_off_by_one",
        r"machine attack(x: u64) -> u8
requires x <= 256u64
{
    x as u8
}
machine main() { let _: u8 = attack(256u64); }",
    );

    // 71. Signed-to-unsigned cast when negative value is possible
    assert_evil_rejected(
        "signed_to_unsigned_cast_negative_possible",
        r"machine attack(x: i32) -> u32 { x as u32 }
machine main() { let _: u32 = attack(-1i32); }",
    );

    // 72. Unsigned-to-signed cast when high bit is possible (`u8 -> i8`)
    assert_evil_rejected(
        "unsigned_to_signed_cast_high_bit_possible",
        r"machine attack(x: u8) -> i8
requires x <= 128u8
{
    x as i8
}
machine main() { let _: i8 = attack(128u8); }",
    );
}

#[test]
fn evil_integer_overflow_wrapping_trapping_shifts_and_div() {
    // 73. Wrapping add `+%` hides wrap-to-zero before checked division
    assert_evil_rejected(
        "wrapping_add_hides_zero_before_division",
        r"machine attack(x: u8) -> u8
requires x > 0u8
{
    let y: u8 = x +% 1u8;
    10u8 / y
}
machine main() { let _: u8 = attack(255u8); }",
    );

    // 74. Wrapping sub `-%` hides wrap-to-255 before checked `+ 1u8`
    assert_evil_rejected(
        "wrapping_sub_hides_overflow_before_add",
        r"machine attack(x: u8) -> u8
requires x > 0u8
{
    let y: u8 = x -% 2u8;
    y + 1u8
}
machine main() { let _: u8 = attack(1u8); }",
    );

    // 75. Trapping operator `+!` inside a machine that does NOT declare `crashes? Trap`
    assert_evil_rejected(
        "trapping_add_without_crashes_trap",
        r"machine attack(a: u8, b: u8) -> u8 { a +! b }
machine main() { let _: u8 = attack(200u8, 100u8); }",
    );

    // 76. Shift left with shift count `<= 8u8` on `u8` (count == 8 is UB/overflow)
    assert_evil_rejected(
        "shift_left_count_ge_width",
        r"machine attack(x: u8, shift: u8) -> u8
requires shift <= 8u8
{
    x << shift
}
machine main() { let _: u8 = attack(1u8, 8u8); }",
    );

    // 77. Signed `i8::MIN / -1i8` overflow even though `b != 0i8` is checked
    assert_evil_rejected(
        "signed_min_div_neg_one_overflow",
        r"machine attack(a: i8, b: i8) -> i8
requires b != 0i8
{
    a / b
}
machine main() { let _: i8 = attack(-128i8, -1i8); }",
    );

    // 78. Chained cast hiding underflow before narrowing (`((x as i16) - 1i16) as u8`)
    assert_evil_rejected(
        "chained_cast_underflow_before_narrowing",
        r"machine attack(x: u8) -> u8 {
    let widened: i16 = x as i16;
    let decremented: i16 = widened - 1i16;
    decremented as u8
}
machine main() { let _: u8 = attack(0u8); }",
    );
}

#[test]
fn legal_integer_overflow_twins_match_psi_and_native() {
    // Guarded `u8` addition and narrowing cast
    assert_legal_twin(
        "legal_guarded_u8_add_and_narrowing_cast",
        r"machine safe_add_cast(x: u64) -> u8
requires x <= 200u64
{
    let small: u8 = x as u8;
    small + 55u8
}
machine main() crashes? Trap {
    match safe_add_cast(200u64) == 255u8 {
        true -> {},
        false -> { crash Trap; },
    };
}",
    );

    // Guarded wrapping result before division
    assert_legal_twin(
        "legal_guarded_wrapping_nonzero_division",
        r"machine safe_div(x: u8) -> u8 {
    let y: u8 = x +% 1u8;
    transition y > 0u8 {
        true -> 10u8 / y,
        false -> 0u8,
    }
}
machine main() crashes? Trap {
    match safe_div(4u8) == 2u8 && safe_div(255u8) == 0u8 {
        true -> {},
        false -> { crash Trap; },
    };
}",
    );

    // Guarded `i8` division excluding `-128 / -1`
    assert_legal_twin(
        "legal_guarded_i8_div_excluding_min_neg_one",
        r"machine safe_i8_div(a: i8, b: i8) -> i8
requires b > 0i8
{
    a / b
}
machine main() crashes? Trap {
    match safe_i8_div(-128i8, 2i8) == -64i8 && safe_i8_div(10i8, 2i8) == 5i8 {
        true -> {},
        false -> { crash Trap; },
    };
}",
    );
}
