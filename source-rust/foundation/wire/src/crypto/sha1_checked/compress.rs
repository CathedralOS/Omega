// SHA-1 block compression, round-58/65 state capture, and cold
// disturbance-vector recompression for `sha1_checked`.
//
// Direct translation of `sha1collisiondetection`'s `lib/sha1.c`
// (https://github.com/cr-marcstevens/sha1collisiondetection/blob/master/lib/sha1.c)
// via RustCrypto's `sha1-checked` (MIT OR Apache-2.0); see `sha1_checked.rs`
// for module overview and license attribution.

use super::BLOCK_SIZE;
use super::ubc_check::Testt;

const K: [u32; 4] = [0x5A827999, 0x6ED9EBA1, 0x8F1BBCDC, 0xCA62C1D6];

#[inline(always)]
fn mix(schedule: &mut [u32; 80], round_index: usize) -> u32 {
    (schedule[round_index - 3]
        ^ schedule[round_index - 8]
        ^ schedule[round_index - 14]
        ^ schedule[round_index - 16])
        .rotate_left(1)
}

#[inline(always)]
fn f1(state_b: u32, state_c: u32, state_d: u32) -> u32 {
    state_d ^ state_b & (state_c ^ state_d)
}

#[inline(always)]
fn f2(state_b: u32, state_c: u32, state_d: u32) -> u32 {
    state_b ^ state_c ^ state_d
}

#[inline(always)]
fn f3(state_b: u32, state_c: u32, state_d: u32) -> u32 {
    (state_b & state_c).wrapping_add(state_d & (state_b ^ state_c))
}

#[inline(always)]
fn f4(state_b: u32, state_c: u32, state_d: u32) -> u32 {
    state_b ^ state_c ^ state_d
}

#[inline(always)]
fn round3_step(
    state_a: u32,
    state_b: &mut u32,
    state_c: u32,
    state_d: u32,
    state_e: &mut u32,
    message_word: u32,
) {
    *state_e = state_e.wrapping_add(
        state_a
            .rotate_left(5)
            .wrapping_add(f3(*state_b, state_c, state_d))
            .wrapping_add(K[2])
            .wrapping_add(message_word),
    );
    *state_b = state_b.rotate_left(30);
}

#[inline(always)]
fn round4_step(
    state_a: u32,
    state_b: &mut u32,
    state_c: u32,
    state_d: u32,
    state_e: &mut u32,
    message_word: u32,
) {
    *state_e = state_e.wrapping_add(
        state_a
            .rotate_left(5)
            .wrapping_add(f4(*state_b, state_c, state_d))
            .wrapping_add(K[3])
            .wrapping_add(message_word),
    );
    *state_b = state_b.rotate_left(30);
}

#[inline(always)]
fn round1_step_bw(
    state_a: u32,
    state_b: &mut u32,
    state_c: u32,
    state_d: u32,
    state_e: &mut u32,
    message_word: u32,
) {
    *state_b = state_b.rotate_right(30);
    *state_e = state_e.wrapping_sub(
        state_a
            .rotate_left(5)
            .wrapping_add(f1(*state_b, state_c, state_d))
            .wrapping_add(K[0])
            .wrapping_add(message_word),
    );
}

#[inline(always)]
fn round2_step_bw(
    state_a: u32,
    state_b: &mut u32,
    state_c: u32,
    state_d: u32,
    state_e: &mut u32,
    message_word: u32,
) {
    *state_b = state_b.rotate_right(30);
    *state_e = state_e.wrapping_sub(
        state_a
            .rotate_left(5)
            .wrapping_add(f2(*state_b, state_c, state_d))
            .wrapping_add(K[1])
            .wrapping_add(message_word),
    );
}

#[inline(always)]
fn round3_step_bw(
    state_a: u32,
    state_b: &mut u32,
    state_c: u32,
    state_d: u32,
    state_e: &mut u32,
    message_word: u32,
) {
    *state_b = state_b.rotate_right(30);
    *state_e = state_e.wrapping_sub(
        state_a
            .rotate_left(5)
            .wrapping_add(f3(*state_b, state_c, state_d))
            .wrapping_add(K[2])
            .wrapping_add(message_word),
    );
}

#[inline(always)]
fn round4_step_bw(
    state_a: u32,
    state_b: &mut u32,
    state_c: u32,
    state_d: u32,
    state_e: &mut u32,
    message_word: u32,
) {
    *state_b = state_b.rotate_right(30);
    *state_e = state_e.wrapping_sub(
        state_a
            .rotate_left(5)
            .wrapping_add(f4(*state_b, state_c, state_d))
            .wrapping_add(K[3])
            .wrapping_add(message_word),
    );
}

#[inline(always)]
fn full_round3_step(
    state_a: u32,
    state_b: &mut u32,
    state_c: u32,
    state_d: u32,
    state_e: &mut u32,
    schedule: &mut [u32; 80],
    round_index: usize,
) {
    schedule[round_index] = mix(schedule, round_index);
    *state_e = state_e.wrapping_add(
        schedule[round_index]
            .wrapping_add(state_a.rotate_left(5))
            .wrapping_add(f3(*state_b, state_c, state_d))
            .wrapping_add(K[2]),
    );
    *state_b = state_b.rotate_left(30);
}

#[inline(always)]
fn full_round4_step(
    state_a: u32,
    state_b: &mut u32,
    state_c: u32,
    state_d: u32,
    state_e: &mut u32,
    schedule: &mut [u32; 80],
    round_index: usize,
) {
    schedule[round_index] = mix(schedule, round_index);
    *state_e = state_e.wrapping_add(
        schedule[round_index]
            .wrapping_add(state_a.rotate_left(5))
            .wrapping_add(f4(*state_b, state_c, state_d))
            .wrapping_add(K[3]),
    );
    *state_b = state_b.rotate_left(30);
}

#[inline]
fn round2_step4(
    state_a: &mut u32,
    state_b: &mut u32,
    state_c: &mut u32,
    state_d: &mut u32,
    state_e: &mut u32,
    schedule: &[u32; 80],
    round_index: usize,
) {
    // 1
    *state_e = state_e.wrapping_add(
        schedule[round_index]
            .wrapping_add(state_a.rotate_left(5))
            .wrapping_add(f2(*state_b, *state_c, *state_d))
            .wrapping_add(K[1]),
    );
    *state_b = state_b.rotate_left(30);

    // 2
    *state_d = state_d.wrapping_add(
        schedule[round_index + 1]
            .wrapping_add(state_e.rotate_left(5))
            .wrapping_add(f2(*state_a, *state_b, *state_c))
            .wrapping_add(K[1]),
    );
    *state_a = state_a.rotate_left(30);

    // 3
    *state_c = state_c.wrapping_add(
        schedule[round_index + 2]
            .wrapping_add(state_d.rotate_left(5))
            .wrapping_add(f2(*state_e, *state_a, *state_b))
            .wrapping_add(K[1]),
    );
    *state_e = state_e.rotate_left(30);

    // 4
    *state_b = state_b.wrapping_add(
        schedule[round_index + 3]
            .wrapping_add(state_c.rotate_left(5))
            .wrapping_add(f2(*state_d, *state_e, *state_a))
            .wrapping_add(K[1]),
    );
    *state_d = state_d.rotate_left(30);
}

#[inline]
fn round3_step4(
    state_a: &mut u32,
    state_b: &mut u32,
    state_c: &mut u32,
    state_d: &mut u32,
    state_e: &mut u32,
    schedule: &[u32; 80],
    round_index: usize,
) {
    // 1
    *state_e = state_e.wrapping_add(
        schedule[round_index]
            .wrapping_add(state_a.rotate_left(5))
            .wrapping_add(f3(*state_b, *state_c, *state_d))
            .wrapping_add(K[2]),
    );
    *state_b = state_b.rotate_left(30);

    // 2
    *state_d = state_d.wrapping_add(
        schedule[round_index + 1]
            .wrapping_add(state_e.rotate_left(5))
            .wrapping_add(f3(*state_a, *state_b, *state_c))
            .wrapping_add(K[2]),
    );
    *state_a = state_a.rotate_left(30);

    // 3
    *state_c = state_c.wrapping_add(
        schedule[round_index + 2]
            .wrapping_add(state_d.rotate_left(5))
            .wrapping_add(f3(*state_e, *state_a, *state_b))
            .wrapping_add(K[2]),
    );
    *state_e = state_e.rotate_left(30);

    // 4
    *state_b = state_b.wrapping_add(
        schedule[round_index + 3]
            .wrapping_add(state_c.rotate_left(5))
            .wrapping_add(f3(*state_d, *state_e, *state_a))
            .wrapping_add(K[2]),
    );
    *state_d = state_d.rotate_left(30);
}

#[inline]
fn round4_step4(
    state_a: &mut u32,
    state_b: &mut u32,
    state_c: &mut u32,
    state_d: &mut u32,
    state_e: &mut u32,
    schedule: &[u32; 80],
    round_index: usize,
) {
    // 1
    *state_e = state_e.wrapping_add(
        schedule[round_index]
            .wrapping_add(state_a.rotate_left(5))
            .wrapping_add(f4(*state_b, *state_c, *state_d))
            .wrapping_add(K[3]),
    );
    *state_b = state_b.rotate_left(30);

    // 2
    *state_d = state_d.wrapping_add(
        schedule[round_index + 1]
            .wrapping_add(state_e.rotate_left(5))
            .wrapping_add(f4(*state_a, *state_b, *state_c))
            .wrapping_add(K[3]),
    );
    *state_a = state_a.rotate_left(30);

    // 3
    *state_c = state_c.wrapping_add(
        schedule[round_index + 2]
            .wrapping_add(state_d.rotate_left(5))
            .wrapping_add(f4(*state_e, *state_a, *state_b))
            .wrapping_add(K[3]),
    );
    *state_e = state_e.rotate_left(30);

    // 4
    *state_b = state_b.wrapping_add(
        schedule[round_index + 3]
            .wrapping_add(state_c.rotate_left(5))
            .wrapping_add(f4(*state_d, *state_e, *state_a))
            .wrapping_add(K[3]),
    );
    *state_d = state_d.rotate_left(30);
}

#[inline(always)]
fn round1_step4(
    state_a: &mut u32,
    state_b: &mut u32,
    state_c: &mut u32,
    state_d: &mut u32,
    state_e: &mut u32,
    schedule: &[u32; 80],
    round_index: usize,
) {
    // 1
    *state_e = state_e.wrapping_add(
        schedule[round_index]
            .wrapping_add(state_a.rotate_left(5))
            .wrapping_add(f1(*state_b, *state_c, *state_d))
            .wrapping_add(K[0]),
    );
    *state_b = state_b.rotate_left(30);

    // 2
    *state_d = state_d.wrapping_add(
        schedule[round_index + 1]
            .wrapping_add(state_e.rotate_left(5))
            .wrapping_add(f1(*state_a, *state_b, *state_c))
            .wrapping_add(K[0]),
    );
    *state_a = state_a.rotate_left(30);

    // 3
    *state_c = state_c.wrapping_add(
        schedule[round_index + 2]
            .wrapping_add(state_d.rotate_left(5))
            .wrapping_add(f1(*state_e, *state_a, *state_b))
            .wrapping_add(K[0]),
    );
    *state_e = state_e.rotate_left(30);

    // 4
    *state_b = state_b.wrapping_add(
        schedule[round_index + 3]
            .wrapping_add(state_c.rotate_left(5))
            .wrapping_add(f1(*state_d, *state_e, *state_a))
            .wrapping_add(K[0]),
    );
    *state_d = state_d.rotate_left(30);
}

#[inline]
fn full_round1_step_expand4(
    state_a: &mut u32,
    state_b: &mut u32,
    state_c: &mut u32,
    state_d: &mut u32,
    state_e: &mut u32,
    schedule: &mut [u32; 80],
    round_index: usize,
) {
    schedule[round_index] = mix(schedule, round_index);
    schedule[round_index + 1] = mix(schedule, round_index + 1);
    schedule[round_index + 2] = mix(schedule, round_index + 2);
    schedule[round_index + 3] = mix(schedule, round_index + 3);
    round1_step4(
        state_a,
        state_b,
        state_c,
        state_d,
        state_e,
        schedule,
        round_index,
    );
}

#[inline]
fn full_round2_step4(
    state_a: &mut u32,
    state_b: &mut u32,
    state_c: &mut u32,
    state_d: &mut u32,
    state_e: &mut u32,
    schedule: &mut [u32; 80],
    round_index: usize,
) {
    schedule[round_index] = mix(schedule, round_index);
    schedule[round_index + 1] = mix(schedule, round_index + 1);
    schedule[round_index + 2] = mix(schedule, round_index + 2);
    schedule[round_index + 3] = mix(schedule, round_index + 3);
    round2_step4(
        state_a,
        state_b,
        state_c,
        state_d,
        state_e,
        schedule,
        round_index,
    );
}

#[inline]
fn full_round3_step4(
    state_a: &mut u32,
    state_b: &mut u32,
    state_c: &mut u32,
    state_d: &mut u32,
    state_e: &mut u32,
    schedule: &mut [u32; 80],
    round_index: usize,
) {
    schedule[round_index] = mix(schedule, round_index);
    schedule[round_index + 1] = mix(schedule, round_index + 1);
    schedule[round_index + 2] = mix(schedule, round_index + 2);
    schedule[round_index + 3] = mix(schedule, round_index + 3);
    round3_step4(
        state_a,
        state_b,
        state_c,
        state_d,
        state_e,
        schedule,
        round_index,
    );
}

#[inline]
fn full_round4_step4(
    state_a: &mut u32,
    state_b: &mut u32,
    state_c: &mut u32,
    state_d: &mut u32,
    state_e: &mut u32,
    schedule: &mut [u32; 80],
    round_index: usize,
) {
    schedule[round_index] = mix(schedule, round_index);
    schedule[round_index + 1] = mix(schedule, round_index + 1);
    schedule[round_index + 2] = mix(schedule, round_index + 2);
    schedule[round_index + 3] = mix(schedule, round_index + 3);
    round4_step4(
        state_a,
        state_b,
        state_c,
        state_d,
        state_e,
        schedule,
        round_index,
    );
}

#[inline]
fn round1_step_bw4(
    state_a: &mut u32,
    state_b: &mut u32,
    state_c: &mut u32,
    state_d: &mut u32,
    state_e: &mut u32,
    message_schedule: &[u32; 80],
    round_index: usize,
) {
    round1_step_bw(
        *state_a,
        state_b,
        *state_c,
        *state_d,
        state_e,
        message_schedule[round_index],
    );
    round1_step_bw(
        *state_b,
        state_c,
        *state_d,
        *state_e,
        state_a,
        message_schedule[round_index - 1],
    );
    round1_step_bw(
        *state_c,
        state_d,
        *state_e,
        *state_a,
        state_b,
        message_schedule[round_index - 2],
    );
    round1_step_bw(
        *state_d,
        state_e,
        *state_a,
        *state_b,
        state_c,
        message_schedule[round_index - 3],
    );
}

#[inline]
fn round2_step_bw4(
    state_a: &mut u32,
    state_b: &mut u32,
    state_c: &mut u32,
    state_d: &mut u32,
    state_e: &mut u32,
    message_schedule: &[u32; 80],
    round_index: usize,
) {
    round2_step_bw(
        *state_a,
        state_b,
        *state_c,
        *state_d,
        state_e,
        message_schedule[round_index],
    );
    round2_step_bw(
        *state_b,
        state_c,
        *state_d,
        *state_e,
        state_a,
        message_schedule[round_index - 1],
    );
    round2_step_bw(
        *state_c,
        state_d,
        *state_e,
        *state_a,
        state_b,
        message_schedule[round_index - 2],
    );
    round2_step_bw(
        *state_d,
        state_e,
        *state_a,
        *state_b,
        state_c,
        message_schedule[round_index - 3],
    );
}

#[inline]
fn round3_step_bw4(
    state_a: &mut u32,
    state_b: &mut u32,
    state_c: &mut u32,
    state_d: &mut u32,
    state_e: &mut u32,
    message_schedule: &[u32; 80],
    round_index: usize,
) {
    round3_step_bw(
        *state_a,
        state_b,
        *state_c,
        *state_d,
        state_e,
        message_schedule[round_index],
    );
    round3_step_bw(
        *state_b,
        state_c,
        *state_d,
        *state_e,
        state_a,
        message_schedule[round_index - 1],
    );
    round3_step_bw(
        *state_c,
        state_d,
        *state_e,
        *state_a,
        state_b,
        message_schedule[round_index - 2],
    );
    round3_step_bw(
        *state_d,
        state_e,
        *state_a,
        *state_b,
        state_c,
        message_schedule[round_index - 3],
    );
}

#[inline]
fn round4_step_bw4(
    state_a: &mut u32,
    state_b: &mut u32,
    state_c: &mut u32,
    state_d: &mut u32,
    state_e: &mut u32,
    message_schedule: &[u32; 80],
    round_index: usize,
) {
    round4_step_bw(
        *state_a,
        state_b,
        *state_c,
        *state_d,
        state_e,
        message_schedule[round_index],
    );
    round4_step_bw(
        *state_b,
        state_c,
        *state_d,
        *state_e,
        state_a,
        message_schedule[round_index - 1],
    );
    round4_step_bw(
        *state_c,
        state_d,
        *state_e,
        *state_a,
        state_b,
        message_schedule[round_index - 2],
    );
    round4_step_bw(
        *state_d,
        state_e,
        *state_a,
        *state_b,
        state_c,
        message_schedule[round_index - 3],
    );
}

fn add_assign(left: &mut [u32; 5], right: [u32; 5]) {
    left[0] = left[0].wrapping_add(right[0]);
    left[1] = left[1].wrapping_add(right[1]);
    left[2] = left[2].wrapping_add(right[2]);
    left[3] = left[3].wrapping_add(right[3]);
    left[4] = left[4].wrapping_add(right[4]);
}

fn compression_w(ihv: &mut [u32; 5], schedule: &[u32; 80]) {
    let [
        mut state_a,
        mut state_b,
        mut state_c,
        mut state_d,
        mut state_e,
    ] = *ihv;

    round1_step4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        schedule,
        0,
    );
    round1_step4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        schedule,
        4,
    );
    round1_step4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        schedule,
        8,
    );
    round1_step4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        schedule,
        12,
    );
    round1_step4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        schedule,
        16,
    );

    round2_step4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        schedule,
        20,
    );
    round2_step4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        schedule,
        24,
    );
    round2_step4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        schedule,
        28,
    );
    round2_step4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        schedule,
        32,
    );
    round2_step4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        schedule,
        36,
    );

    round3_step4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        schedule,
        40,
    );
    round3_step4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        schedule,
        44,
    );
    round3_step4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        schedule,
        48,
    );
    round3_step4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        schedule,
        52,
    );
    round3_step4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        schedule,
        56,
    );

    round4_step4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        schedule,
        60,
    );
    round4_step4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        schedule,
        64,
    );
    round4_step4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        schedule,
        68,
    );
    round4_step4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        schedule,
        72,
    );
    round4_step4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        schedule,
        76,
    );

    add_assign(ihv, [state_a, state_b, state_c, state_d, state_e]);
}

// Runs standard 80-round SHA-1 compression while expanding `w` in place and
// returning the intermediate states at rounds 58 and 65, which are the two
// pivot steps used by all 32 disturbance vectors in `ubc_check::SHA1_DVS`.
fn compression_states(ihv: &mut [u32; 5], schedule: &mut [u32; 80]) -> ([u32; 5], [u32; 5]) {
    let [
        mut state_a,
        mut state_b,
        mut state_c,
        mut state_d,
        mut state_e,
    ] = *ihv;

    round1_step4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        schedule,
        0,
    );
    round1_step4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        schedule,
        4,
    );
    round1_step4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        schedule,
        8,
    );
    round1_step4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        schedule,
        12,
    );

    full_round1_step_expand4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        schedule,
        16,
    );

    full_round2_step4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        schedule,
        20,
    );
    full_round2_step4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        schedule,
        24,
    );
    full_round2_step4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        schedule,
        28,
    );
    full_round2_step4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        schedule,
        32,
    );
    full_round2_step4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        schedule,
        36,
    );

    full_round3_step4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        schedule,
        40,
    );
    full_round3_step4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        schedule,
        44,
    );
    full_round3_step4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        schedule,
        48,
    );
    full_round3_step4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        schedule,
        52,
    );

    full_round3_step(
        state_e,
        &mut state_a,
        state_b,
        state_c,
        &mut state_d,
        schedule,
        56,
    );
    full_round3_step(
        state_d,
        &mut state_e,
        state_a,
        state_b,
        &mut state_c,
        schedule,
        57,
    );

    // Store state58
    let state_58 = [state_a, state_b, state_c, state_d, state_e];

    full_round3_step(
        state_c,
        &mut state_d,
        state_e,
        state_a,
        &mut state_b,
        schedule,
        58,
    );
    full_round3_step(
        state_b,
        &mut state_c,
        state_d,
        state_e,
        &mut state_a,
        schedule,
        59,
    );

    full_round4_step4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        schedule,
        60,
    );
    full_round4_step(
        state_b,
        &mut state_c,
        state_d,
        state_e,
        &mut state_a,
        schedule,
        64,
    );

    // Store state65
    let state_65 = [state_a, state_b, state_c, state_d, state_e];

    full_round4_step(
        state_a,
        &mut state_b,
        state_c,
        state_d,
        &mut state_e,
        schedule,
        65,
    );
    full_round4_step(
        state_e,
        &mut state_a,
        state_b,
        state_c,
        &mut state_d,
        schedule,
        66,
    );
    full_round4_step(
        state_d,
        &mut state_e,
        state_a,
        state_b,
        &mut state_c,
        schedule,
        67,
    );

    full_round4_step4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        schedule,
        68,
    );
    full_round4_step4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        schedule,
        72,
    );
    full_round4_step4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        schedule,
        76,
    );

    add_assign(ihv, [state_a, state_b, state_c, state_d, state_e]);
    (state_58, state_65)
}

// Steps backward from the saved round-58 state to recover the implied input
// chaining value `ihvin`, then forward to round 80 to produce `ihvout` under
// the perturbed message schedule `me2`.
fn recompress_fast_58(
    ihvin: &mut [u32; 5],
    ihvout: &mut [u32; 5],
    me2: &[u32; 80],
    state: &[u32; 5],
) {
    let [
        mut state_a,
        mut state_b,
        mut state_c,
        mut state_d,
        mut state_e,
    ] = *state;

    round3_step_bw(
        state_d,
        &mut state_e,
        state_a,
        state_b,
        &mut state_c,
        me2[57],
    );
    round3_step_bw(
        state_e,
        &mut state_a,
        state_b,
        state_c,
        &mut state_d,
        me2[56],
    );

    round3_step_bw4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        me2,
        55,
    );
    round3_step_bw4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        me2,
        51,
    );
    round3_step_bw4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        me2,
        47,
    );
    round3_step_bw4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        me2,
        43,
    );

    round2_step_bw4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        me2,
        39,
    );
    round2_step_bw4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        me2,
        35,
    );
    round2_step_bw4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        me2,
        31,
    );
    round2_step_bw4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        me2,
        27,
    );
    round2_step_bw4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        me2,
        23,
    );

    round1_step_bw4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        me2,
        19,
    );
    round1_step_bw4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        me2,
        15,
    );
    round1_step_bw4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        me2,
        11,
    );
    round1_step_bw4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        me2,
        7,
    );
    round1_step_bw4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        me2,
        3,
    );

    *ihvin = [state_a, state_b, state_c, state_d, state_e];
    [state_a, state_b, state_c, state_d, state_e] = *state;

    round3_step(
        state_c,
        &mut state_d,
        state_e,
        state_a,
        &mut state_b,
        me2[58],
    );
    round3_step(
        state_b,
        &mut state_c,
        state_d,
        state_e,
        &mut state_a,
        me2[59],
    );

    round4_step4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        me2,
        60,
    );
    round4_step4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        me2,
        64,
    );
    round4_step4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        me2,
        68,
    );
    round4_step4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        me2,
        72,
    );
    round4_step4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        me2,
        76,
    );

    ihvout[0] = ihvin[0].wrapping_add(state_a);
    ihvout[1] = ihvin[1].wrapping_add(state_b);
    ihvout[2] = ihvin[2].wrapping_add(state_c);
    ihvout[3] = ihvin[3].wrapping_add(state_d);
    ihvout[4] = ihvin[4].wrapping_add(state_e);
}

// Same backward/forward recompression pivot as `recompress_fast_58`, starting
// from round 65 for disturbance vectors with `Testt::T65`.
fn recompress_fast_65(
    ihvin: &mut [u32; 5],
    ihvout: &mut [u32; 5],
    me2: &[u32; 80],
    state: &[u32; 5],
) {
    let [
        mut state_a,
        mut state_b,
        mut state_c,
        mut state_d,
        mut state_e,
    ] = *state;

    round4_step_bw(
        state_b,
        &mut state_c,
        state_d,
        state_e,
        &mut state_a,
        me2[64],
    );
    round4_step_bw4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        me2,
        63,
    );

    round3_step_bw4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        me2,
        59,
    );
    round3_step_bw4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        me2,
        55,
    );
    round3_step_bw4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        me2,
        51,
    );
    round3_step_bw4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        me2,
        47,
    );
    round3_step_bw4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        me2,
        43,
    );

    round2_step_bw4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        me2,
        39,
    );
    round2_step_bw4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        me2,
        35,
    );
    round2_step_bw4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        me2,
        31,
    );
    round2_step_bw4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        me2,
        27,
    );
    round2_step_bw4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        me2,
        23,
    );

    round1_step_bw4(
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        me2,
        19,
    );
    round1_step_bw4(
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        &mut state_e,
        me2,
        15,
    );
    round1_step_bw4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        me2,
        11,
    );
    round1_step_bw4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        me2,
        7,
    );
    round1_step_bw4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        me2,
        3,
    );

    *ihvin = [state_a, state_b, state_c, state_d, state_e];
    [state_a, state_b, state_c, state_d, state_e] = *state;

    round4_step(
        state_a,
        &mut state_b,
        state_c,
        state_d,
        &mut state_e,
        me2[65],
    );
    round4_step(
        state_e,
        &mut state_a,
        state_b,
        state_c,
        &mut state_d,
        me2[66],
    );
    round4_step(
        state_d,
        &mut state_e,
        state_a,
        state_b,
        &mut state_c,
        me2[67],
    );

    round4_step4(
        &mut state_c,
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        me2,
        68,
    );
    round4_step4(
        &mut state_d,
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        me2,
        72,
    );
    round4_step4(
        &mut state_e,
        &mut state_a,
        &mut state_b,
        &mut state_c,
        &mut state_d,
        me2,
        76,
    );

    ihvout[0] = ihvin[0].wrapping_add(state_a);
    ihvout[1] = ihvin[1].wrapping_add(state_b);
    ihvout[2] = ihvin[2].wrapping_add(state_c);
    ihvout[3] = ihvin[3].wrapping_add(state_d);
    ihvout[4] = ihvin[4].wrapping_add(state_e);
}

fn recompression_step(
    step: Testt,
    ihvin: &mut [u32; 5],
    ihvout: &mut [u32; 5],
    me2: &[u32; 80],
    state: &[u32; 5],
) {
    match step {
        Testt::T58 => {
            recompress_fast_58(ihvin, ihvout, me2, state);
        }
        Testt::T65 => {
            recompress_fast_65(ihvin, ihvout, me2, state);
        }
    }
}

#[inline(always)]
fn xor(left: &[u32; 5], right: &[u32; 5]) -> u32 {
    left[0] ^ right[0]
        | left[1] ^ right[1]
        | left[2] ^ right[2]
        | left[3] ^ right[3]
        | left[4] ^ right[4]
}

// Kept out-of-line because `ubc_check` filters out almost all benign blocks.
// When a perturbed schedule reproduces `state`, we re-compress `m1` twice more
// so the mitigated digest diverges from the colliding pair.
#[cold]
#[inline(never)]
fn verify_disturbance_vectors(
    state: &mut [u32; 5],
    m1: &[u32; 80],
    state_58: &[u32; 5],
    state_65: &[u32; 5],
    ubc_mask: u32,
    found_collision: &mut bool,
) {
    let mut m2 = [0u32; 80];
    let mut ihv2 = [0u32; 5];
    let mut recompressed_state = [0u32; 5];
    let mut remaining_candidate_mask = ubc_mask;
    while remaining_candidate_mask != 0 {
        let disturbance_vector_index = remaining_candidate_mask.trailing_zeros() as usize;
        remaining_candidate_mask &= remaining_candidate_mask - 1;
        let disturbance_vector = &super::ubc_check::SHA1_DVS[disturbance_vector_index];
        debug_assert_eq!(disturbance_vector.maskb as usize, disturbance_vector_index);
        for schedule_word_index in 0..80 {
            m2[schedule_word_index] =
                m1[schedule_word_index] ^ disturbance_vector.dm[schedule_word_index];
        }

        recompression_step(
            disturbance_vector.testt,
            &mut ihv2,
            &mut recompressed_state,
            &m2,
            match disturbance_vector.testt {
                Testt::T58 => state_58,
                Testt::T65 => state_65,
            },
        );

        if 0 == xor(&recompressed_state, state) {
            *found_collision = true;
            compression_w(state, m1);
            compression_w(state, m1);
            break;
        }
    }
}

#[inline]
pub(super) fn compress(
    state: &mut [u32; 5],
    found_collision: &mut bool,
    blocks: &[[u8; BLOCK_SIZE]],
) {
    let mut m1 = [0u32; 80];

    for block in blocks.iter() {
        for (schedule_word, word_bytes) in m1[..16].iter_mut().zip(block.as_chunks::<4>().0) {
            *schedule_word = u32::from_be_bytes(*word_bytes);
        }

        let (state_58, state_65) = compression_states(state, &mut m1);
        let ubc_mask = super::ubc_check::ubc_check(&m1);
        if ubc_mask != 0 {
            verify_disturbance_vectors(state, &m1, &state_58, &state_65, ubc_mask, found_collision);
        }
    }
}

#[inline]
pub(super) fn finalize(
    state: &mut [u32; 5],
    compressed_byte_count: u64,
    remaining_bytes: &[u8],
    found_collision: &mut bool,
) {
    let message_bit_count = (compressed_byte_count + remaining_bytes.len() as u64) << 3;
    let remaining_byte_count = remaining_bytes.len();

    let mut padded_block = [0u8; BLOCK_SIZE];
    padded_block[..remaining_byte_count].copy_from_slice(remaining_bytes);
    padded_block[remaining_byte_count] = 0x80;

    if remaining_byte_count >= 56 {
        compress(state, found_collision, core::slice::from_ref(&padded_block));
        padded_block.fill(0);
    }

    padded_block[56..64].copy_from_slice(&message_bit_count.to_be_bytes());
    compress(state, found_collision, core::slice::from_ref(&padded_block));
}
