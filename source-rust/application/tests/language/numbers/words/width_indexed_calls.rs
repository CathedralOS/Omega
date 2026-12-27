// Tests that width-generic calls preserve the semantic bit-width and sign of
// partial-width integers across register and stack parameter slots.

use super::program;

#[test]
fn a_width_generic_identity_preserves_the_high_bit_and_the_sign() {
    let source = r"
machine unsigned_id<const N: u64>(value: u<N>) -> u<N>
requires N > 0u64 { value }
machine signed_id<const N: u64>(value: i<N>) -> i<N>
requires N > 0u64 { value }
machine main() crashes? Trap {
    match unsigned_id::<1u64>(1u1) == 1u1
        && unsigned_id::<13u64>(8191u13) == 8191u13
        && unsigned_id::<24u64>(16777215u24) == 16777215u24
        && signed_id::<13u64>(-37i13) == -37i13
        && signed_id::<13u64>(-1i13) < unsigned_id::<24u64>(0u24) {
        true -> {}, false -> { crash Trap; },
    };
}";
    program::assert_silent_return(source);
}

// Nine parameters spill the last `u24` past the integer argument registers onto
// the stack on both SysV x86_64 and ARM64, checking stack-slot width preservation.
#[test]
fn a_partial_word_in_the_ninth_parameter_returns_with_its_high_bit() {
    let source = r"
machine ninth(a: u24, b: u24, c: u24, d: u24, e: u24,
              f: u24, g: u24, h: u24, last: u24) -> u24 { last }
machine main() crashes? Trap {
    match ninth(1u24, 2u24, 3u24, 4u24, 5u24, 6u24, 7u24, 8u24, 8388613u24) == 8388613u24 {
        true -> {}, false -> { crash Trap; },
    };
}";
    program::assert_silent_return(source);
}
