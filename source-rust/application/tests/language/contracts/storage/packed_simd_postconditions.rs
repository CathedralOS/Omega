// We check that checked SIMD integer operations supply lazy per-lane scalar
// terms for postconditions and reads across wrapping/saturating arithmetic,
// bitwise ops, fixed shuffles, shifts, little-endian loads/stores, multi-step
// chains, and in-place updates, while failing closed on wrong lanes, wrong
// operators, overwritten lanes, and omitted callee contracts.

use super::program;

#[test]
fn vpaddd_checked_proves_all_four_wrapping_lanes_and_runs_psi_and_native() {
    let source = r#"asm machine vpaddd_checked(
    destination: @write [u32; 4],
    left: @[u32; 4],
    right: @[u32; 4]
)
    ensures destination[0u64] == left[0u64] +% right[0u64]
    ensures destination[1u64] == left[1u64] +% right[1u64]
    ensures destination[2u64] == left[2u64] +% right[2u64]
    ensures destination[3u64] == left[3u64] +% right[3u64]
{
    vpaddd $destination, left, right;
    ret;
}

machine require_equal_u32(actual: u32, expected: u32)
    requires actual == expected
{
}

machine main() {
    let left: [u32; 4] = [4294967295u32, 10u32, 20u32, 30u32];
    let right: [u32; 4] = [5u32, 1u32, 2u32, 3u32];
    let destination: [u32; 4];
    vpaddd_checked(@write destination, @left, @right);
    require_equal_u32(destination[0u64], 4u32);
    require_equal_u32(destination[1u64], 11u32);
    require_equal_u32(destination[2u64], 22u32);
    require_equal_u32(destination[3u64], 33u32);
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn vpaddd_checked_refuses_wrong_lane_and_wrong_operator() {
    let wrong_lane = r#"asm machine vpaddd_wrong_lane(
    destination: @write [u32; 4],
    left: @[u32; 4],
    right: @[u32; 4]
)
    ensures destination[0u64] == left[1u64] +% right[1u64]
{
    vpaddd $destination, left, right;
    ret;
}

machine main() {
    let left: [u32; 4] = [1u32, 2u32, 3u32, 4u32];
    let right: [u32; 4] = [5u32, 6u32, 7u32, 8u32];
    let destination: [u32; 4];
    vpaddd_wrong_lane(@write destination, @left, @right);
}
"#;
    program::assert_check_refused(
        wrong_lane,
        &["cannot prove ensures contract for exit from vpaddd_wrong_lane"],
    );

    let wrong_operator = r#"asm machine vpaddd_wrong_op(
    destination: @write [u32; 4],
    left: @[u32; 4],
    right: @[u32; 4]
)
    ensures destination[0u64] == left[0u64] -% right[0u64]
{
    vpaddd $destination, left, right;
    ret;
}

machine main() {
    let left: [u32; 4] = [1u32, 2u32, 3u32, 4u32];
    let right: [u32; 4] = [5u32, 6u32, 7u32, 8u32];
    let destination: [u32; 4];
    vpaddd_wrong_op(@write destination, @left, @right);
}
"#;
    program::assert_check_refused(
        wrong_operator,
        &["cannot prove ensures contract for exit from vpaddd_wrong_op"],
    );
}

#[test]
fn packed_bitwise_ops_prove_lane_identities_and_andnot_order() {
    let positive = r#"asm machine xor_and_andnot_checked(
    xor_out: @write [u32; 4],
    and_out: @write [u32; 4],
    andn_out: @write [u32; 4],
    left: @[u32; 4],
    right: @[u32; 4]
)
    ensures xor_out[0u64] == (left[0u64] ^ right[0u64])
    ensures and_out[2u64] == (left[2u64] & right[2u64])
    ensures andn_out[3u64] == ((~left[3u64]) & right[3u64])
{
    vpxor_u32x4 $xor_out, left, right;
    vpand_u32x4 $and_out, left, right;
    vpandn_u32x4 $andn_out, left, right;
    ret;
}

machine require_equal_u32(actual: u32, expected: u32)
    requires actual == expected
{
}

machine main() {
    let left: [u32; 4] = [15u32, 2u32, 12u32, 3u32];
    let right: [u32; 4] = [10u32, 4u32, 10u32, 7u32];
    let xor_out: [u32; 4];
    let and_out: [u32; 4];
    let andn_out: [u32; 4];
    xor_and_andnot_checked(@write xor_out, @write and_out, @write andn_out, @left, @right);
    require_equal_u32(xor_out[0u64], 5u32);
    require_equal_u32(and_out[2u64], 8u32);
    require_equal_u32(andn_out[3u64], 4u32);
}
"#;
    program::assert_silent_return(positive);

    let flipped_andn = r#"asm machine andn_wrong_order(
    destination: @write [u32; 4],
    left: @[u32; 4],
    right: @[u32; 4]
)
    ensures destination[0u64] == (left[0u64] & (~right[0u64]))
{
    vpandn_u32x4 $destination, left, right;
    ret;
}

machine main() {
    let left: [u32; 4] = [3u32, 0u32, 0u32, 0u32];
    let right: [u32; 4] = [7u32, 0u32, 0u32, 0u32];
    let destination: [u32; 4];
    andn_wrong_order(@write destination, @left, @right);
}
"#;
    program::assert_check_refused(
        flipped_andn,
        &["cannot prove ensures contract for exit from andn_wrong_order"],
    );
}

#[test]
fn packed_shuffle_and_shifts_prove_lane_postconditions() {
    let positive = r#"asm machine shuffle_and_shift_checked(
    shuffled: @write [u32; 4],
    shifted_left: @write [u32; 4],
    shifted_right: @write [u32; 4],
    source: @[u32; 4]
)
    ensures shuffled[0u64] == source[1u64]
    ensures shuffled[1u64] == source[0u64]
    ensures shuffled[2u64] == source[3u64]
    ensures shuffled[3u64] == source[2u64]
    ensures shifted_left[0u64] == (source[0u64] <<% 4u8)
    ensures shifted_right[1u64] == (source[1u64] >> 2u8)
{
    vpshufd $shuffled, source, 177;
    vpslld $shifted_left, source, 4;
    vpsrld $shifted_right, source, 2;
    ret;
}

machine require_equal_u32(actual: u32, expected: u32)
    requires actual == expected
{
}

machine main() {
    let source: [u32; 4] = [268435457u32, 40u32, 300u32, 400u32];
    let shuffled: [u32; 4];
    let shifted_left: [u32; 4];
    let shifted_right: [u32; 4];
    shuffle_and_shift_checked(
        @write shuffled,
        @write shifted_left,
        @write shifted_right,
        @source
    );
    require_equal_u32(shuffled[0u64], 40u32);
    require_equal_u32(shuffled[1u64], 268435457u32);
    require_equal_u32(shuffled[2u64], 400u32);
    require_equal_u32(shuffled[3u64], 300u32);
    require_equal_u32(shifted_left[0u64], 16u32);
    require_equal_u32(shifted_right[1u64], 10u32);
}
"#;
    program::assert_silent_return(positive);

    let wrong_shuffle_lane = r#"asm machine shuffle_wrong_lane(
    destination: @write [u32; 4],
    source: @[u32; 4]
)
    ensures destination[0u64] == source[0u64]
{
    vpshufd $destination, source, 177;
    ret;
}

machine main() {
    let source: [u32; 4] = [1u32, 2u32, 3u32, 4u32];
    let destination: [u32; 4];
    shuffle_wrong_lane(@write destination, @source);
}
"#;
    program::assert_check_refused(
        wrong_shuffle_lane,
        &["cannot prove ensures contract for exit from shuffle_wrong_lane"],
    );
}

#[test]
fn packed_little_endian_load_and_store_prove_byte_and_word_postconditions() {
    let positive = r#"asm machine store_le_checked(
    bytes: @write [u8; 16],
    words: @[u32; 4]
)
    ensures bytes[0u64] == ((words[0u64] & 255u32) as u8)
    ensures bytes[1u64] == (((words[0u64] >> 8u8) & 255u32) as u8)
    ensures bytes[2u64] == (((words[0u64] >> 16u8) & 255u32) as u8)
    ensures bytes[3u64] == (((words[0u64] >> 24u8) & 255u32) as u8)
    ensures bytes[4u64] == ((words[1u64] & 255u32) as u8)
{
    vstore_le_u32x4 $bytes, words;
    ret;
}

asm machine load_le_checked(
    words: @write [u32; 4],
    bytes: @[u8; 16]
)
    ensures words[0u64] == (
        (bytes[0u64] as u32)
        | ((bytes[1u64] as u32) <<% 8u8)
        | ((bytes[2u64] as u32) <<% 16u8)
        | ((bytes[3u64] as u32) <<% 24u8)
    )
{
    vload_le_u32x4 $words, bytes;
    ret;
}

machine require_equal_u8(actual: u8, expected: u8)
    requires actual == expected
{
}

machine require_equal_u32(actual: u32, expected: u32)
    requires actual == expected
{
}

machine main() {
    let words: [u32; 4] = [305419896u32, 200u32, 0u32, 0u32];
    let bytes: [u8; 16];
    store_le_checked(@write bytes, @words);
    require_equal_u8(bytes[0u64], 120u8);
    require_equal_u8(bytes[1u64], 86u8);
    require_equal_u8(bytes[4u64], 200u8);
    let roundtrip: [u32; 4];
    load_le_checked(@write roundtrip, @bytes);
    require_equal_u32(roundtrip[0u64], 305419896u32);
}
"#;
    program::assert_silent_return(positive);

    let wrong_byte = r#"asm machine store_le_wrong_byte(
    bytes: @write [u8; 16],
    words: @[u32; 4]
)
    ensures bytes[1u64] == ((words[0u64] & 255u32) as u8)
{
    vstore_le_u32x4 $bytes, words;
    ret;
}

machine main() {
    let words: [u32; 4] = [305419896u32, 0u32, 0u32, 0u32];
    let bytes: [u8; 16];
    store_le_wrong_byte(@write bytes, @words);
}
"#;
    program::assert_check_refused(
        wrong_byte,
        &["cannot prove ensures contract for exit from store_le_wrong_byte"],
    );
}

#[test]
fn packed_multi_step_chain_composes_and_in_place_update_tracks_old_input() {
    let source = r#"asm machine chain_add_xor_shuffle(
    destination: @write [u32; 4],
    scratch_sum: @mutable [u32; 4],
    scratch_xor: @mutable [u32; 4],
    left: @[u32; 4],
    right: @[u32; 4],
    mask: @[u32; 4]
)
    ensures destination[0u64] == ((left[1u64] +% right[1u64]) ^ mask[1u64])
    ensures destination[1u64] == ((left[0u64] +% right[0u64]) ^ mask[0u64])
{
    vpaddd $scratch_sum, left, right;
    vpxor_u32x4 $scratch_xor, scratch_sum, mask;
    vpshufd $destination, scratch_xor, 177;
    ret;
}

asm machine vpaddd_in_place(
    accumulator: @mutable [u32; 4],
    delta: @[u32; 4]
)
    ensures accumulator[0u64] == old(accumulator[0u64]) +% delta[0u64]
    ensures accumulator[3u64] == old(accumulator[3u64]) +% delta[3u64]
{
    vpaddd $accumulator, accumulator, delta;
    ret;
}

machine require_equal_u32(actual: u32, expected: u32)
    requires actual == expected
{
}

machine main() {
    let left: [u32; 4] = [10u32, 20u32, 0u32, 0u32];
    let right: [u32; 4] = [5u32, 7u32, 0u32, 0u32];
    let mask: [u32; 4] = [3u32, 1u32, 0u32, 0u32];
    let scratch_sum: [u32; 4] = [0u32, 0u32, 0u32, 0u32];
    let scratch_xor: [u32; 4] = [0u32, 0u32, 0u32, 0u32];
    let destination: [u32; 4];
    chain_add_xor_shuffle(
        @write destination,
        @mutable scratch_sum,
        @mutable scratch_xor,
        @left,
        @right,
        @mask
    );
    require_equal_u32(destination[0u64], 26u32);
    require_equal_u32(destination[1u64], 12u32);

    let accumulator: [u32; 4] = [100u32, 0u32, 0u32, 4294967295u32];
    let delta: [u32; 4] = [23u32, 0u32, 0u32, 2u32];
    vpaddd_in_place(@mutable accumulator, @delta);
    require_equal_u32(accumulator[0u64], 123u32);
    require_equal_u32(accumulator[3u64], 1u32);
}
"#;
    program::assert_silent_return(source);

    let missing_old = r#"asm machine vpaddd_in_place_wrong(
    accumulator: @mutable [u32; 4],
    delta: @[u32; 4]
)
    ensures accumulator[0u64] == accumulator[0u64] +% delta[0u64]
{
    vpaddd $accumulator, accumulator, delta;
    ret;
}

machine main() {
    let accumulator: [u32; 4] = [1u32, 0u32, 0u32, 0u32];
    let delta: [u32; 4] = [2u32, 0u32, 0u32, 0u32];
    vpaddd_in_place_wrong(@mutable accumulator, @delta);
}
"#;
    program::assert_check_refused(
        missing_old,
        &["cannot prove ensures contract for exit from vpaddd_in_place_wrong"],
    );
}

#[test]
fn later_lane_write_retires_overwritten_lane_and_preserves_siblings() {
    let positive = r#"asm machine vpaddd_checked(
    destination: @write [u32; 4],
    left: @[u32; 4],
    right: @[u32; 4]
)
    ensures destination[0u64] == left[0u64] +% right[0u64]
    ensures destination[1u64] == left[1u64] +% right[1u64]
{
    vpaddd $destination, left, right;
    ret;
}

machine write_lane_one(
    destination: @write [u32; 4],
    left: @[u32; 4],
    right: @[u32; 4]
)
    ensures destination[0u64] == left[0u64] +% right[0u64]
    ensures destination[1u64] == 99u32
{
    vpaddd_checked(destination, left, right);
    destination[1u64] = 99u32;
}

machine main() {
    let left: [u32; 4] = [1u32, 2u32, 3u32, 4u32];
    let right: [u32; 4] = [5u32, 6u32, 7u32, 8u32];
    let destination: [u32; 4];
    write_lane_one(@write destination, @left, @right);
}
"#;
    program::assert_silent_return(positive);

    let stale_lane = positive.replace(
        "ensures destination[1u64] == 99u32",
        "ensures destination[1u64] == left[1u64] +% right[1u64]",
    );
    program::assert_check_refused(
        &stale_lane,
        &["cannot prove ensures contract for exit from write_lane_one"],
    );
}

#[test]
fn caller_only_observes_declared_callee_ensures_for_packed_writes() {
    let omitted_ensures = r#"asm machine vpaddd_opaque(
    destination: @write [u32; 4],
    left: @[u32; 4],
    right: @[u32; 4]
) {
    vpaddd $destination, left, right;
    ret;
}

machine require_equal_u32(actual: u32, expected: u32)
    requires actual == expected
{
}

machine main() {
    let left: [u32; 4] = [1u32, 2u32, 3u32, 4u32];
    let right: [u32; 4] = [5u32, 6u32, 7u32, 8u32];
    let destination: [u32; 4];
    vpaddd_opaque(@write destination, @left, @right);
    require_equal_u32(destination[0u64], 6u32);
}
"#;
    program::assert_check_refused(
        omitted_ensures,
        &["cannot prove requires contract for call require_equal_u32"],
    );
}

#[test]
fn packed_saturating_add_proves_matching_carrier_and_refuses_wrapping_operator() {
    let positive = r#"asm machine vpaddusb_checked(
    destination: @write [u8; 16],
    left: @[u8; 16],
    right: @[u8; 16]
)
    ensures destination[0u64] == left[0u64] +| right[0u64]
    ensures destination[15u64] == left[15u64] +| right[15u64]
{
    vpaddusb $destination, left, right;
    ret;
}

machine require_equal_u8(actual: u8, expected: u8)
    requires actual == expected
{
}

machine main() {
    let left: [u8; 16] = [
        200u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 10u8
    ];
    let right: [u8; 16] = [
        100u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 25u8
    ];
    let destination: [u8; 16];
    vpaddusb_checked(@write destination, @left, @right);
    require_equal_u8(destination[0u64], 255u8);
    require_equal_u8(destination[15u64], 35u8);
}
"#;
    program::assert_silent_return(positive);

    let wrong_wrapping = positive.replace("left[0u64] +| right[0u64]", "left[0u64] +% right[0u64]");
    program::assert_check_refused(
        &wrong_wrapping,
        &["cannot prove ensures contract for exit from vpaddusb_checked"],
    );
}
