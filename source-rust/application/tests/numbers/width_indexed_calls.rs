//! Omega calls keep the semantic width of values travelling in integer registers.
use super::program;

#[test]
fn a_width_generic_identity_preserves_the_high_bit_and_the_sign() {
    let source = r"
machine unsigned_id<const N: u64>(value: u<N>) -> u<N>
requires N > 0u64 crashes none { value }
machine signed_id<const N: u64>(value: i<N>) -> i<N>
requires N > 0u64 crashes none { value }
machine main() crashes Trap {
    match unsigned_id::<1u64>(1u1) == 1u1
        && unsigned_id::<13u64>(8191u13) == 8191u13
        && unsigned_id::<24u64>(16777215u24) == 16777215u24
        && signed_id::<13u64>(-37i13) == -37i13
        && signed_id::<13u64>(-1i13) < unsigned_id::<24u64>(0u24) {
        true -> {}, false -> { crash Trap; },
    }
}";
    program::assert_silent_return(source);
}
