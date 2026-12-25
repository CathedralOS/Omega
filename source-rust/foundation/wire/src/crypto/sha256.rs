// FIPS 180-4 SHA-256 streaming hasher for externally mandated commitments
// (Mach-O `LC_CODE_SIGNATURE`, Git SHA-256 objects, bundled store keys).
// Uses runtime-dispatched hardware SHA-256 kernels (AArch64 `sha2` and x86-64
// `sha` + `sse4.1` + `ssse3`) with a pure-safe scalar fallback.

const INITIAL_CHAINING_STATE: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

const ROUND_CONSTANTS: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

/// Streaming FIPS 180-4 SHA-256 hasher.
#[derive(Clone, Debug)]
pub struct Sha256 {
    state: [u32; 8],   // Running big-endian FIPS 180-4 chaining state (H0..H7).
    buffer: [u8; 64],  // Staging buffer for an incomplete 64-byte block.
    buffer_len: usize, // Valid byte count in `buffer` (always < 64 between calls).
    total_bytes: u64,  // Wrapping total byte count; converted to bit length on finalize.
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    /// Creates a new SHA-256 hasher initialized to the FIPS 180-4 IV.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            state: INITIAL_CHAINING_STATE,
            buffer: [0u8; 64],
            buffer_len: 0,
            total_bytes: 0,
        }
    }

    /// Computes the SHA-256 digest of `data` in one call.
    #[must_use]
    pub fn digest(data: impl AsRef<[u8]>) -> [u8; 32] {
        let mut hasher = Self::new();
        hasher.update(data);
        hasher.finalize()
    }

    /// Feeds `data` into the running SHA-256 state.
    pub fn update(&mut self, data: impl AsRef<[u8]>) {
        let mut remaining_input = data.as_ref();
        if remaining_input.is_empty() {
            return;
        }
        self.total_bytes = self.total_bytes.wrapping_add(remaining_input.len() as u64);

        if self.buffer_len > 0 {
            let buffer_fill_byte_count = (64 - self.buffer_len).min(remaining_input.len());
            self.buffer[self.buffer_len..self.buffer_len + buffer_fill_byte_count]
                .copy_from_slice(&remaining_input[..buffer_fill_byte_count]);
            self.buffer_len += buffer_fill_byte_count;
            remaining_input = &remaining_input[buffer_fill_byte_count..];
            if self.buffer_len == 64 {
                compress_block(&mut self.state, &self.buffer);
                self.buffer_len = 0;
            }
        }

        let (complete_blocks, trailing_bytes) = remaining_input.as_chunks::<64>();
        compress_blocks(&mut self.state, complete_blocks);

        if !trailing_bytes.is_empty() {
            self.buffer[..trailing_bytes.len()].copy_from_slice(trailing_bytes);
            self.buffer_len = trailing_bytes.len();
        }
    }

    /// Finalizes the SHA-256 digest and returns the 32-byte big-endian hash.
    #[must_use]
    pub fn finalize(mut self) -> [u8; 32] {
        let message_bit_count = self.total_bytes.wrapping_mul(8);
        self.buffer[self.buffer_len] = 0x80;
        self.buffer_len += 1;

        // The 8-byte big-endian bit length occupies bytes 56..64; if the `0x80`
        // terminator pushed `buffer_len` past 56, flush this block and pad a new one.
        if self.buffer_len > 56 {
            self.buffer[self.buffer_len..64].fill(0);
            compress_block(&mut self.state, &self.buffer);
            self.buffer_len = 0;
        }

        self.buffer[self.buffer_len..56].fill(0);
        self.buffer[56..64].copy_from_slice(&message_bit_count.to_be_bytes());
        compress_block(&mut self.state, &self.buffer);

        let mut digest_bytes = [0u8; 32];
        for (digest_word_bytes, chaining_word) in digest_bytes
            .as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(self.state)
        {
            *digest_word_bytes = chaining_word.to_be_bytes();
        }
        digest_bytes
    }
}

#[inline]
fn compress_blocks(chaining_state: &mut [u32; 8], blocks: &[[u8; 64]]) {
    if blocks.is_empty() {
        return;
    }
    #[cfg(target_arch = "aarch64")]
    {
        if simd::try_compress_blocks_aarch64(chaining_state, blocks) {
            return;
        }
    }
    #[cfg(target_arch = "x86_64")]
    {
        if simd::try_compress_blocks_x86_64(chaining_state, blocks) {
            return;
        }
    }
    for block in blocks {
        compress_block_scalar(chaining_state, block);
    }
}

#[inline]
fn compress_block(chaining_state: &mut [u32; 8], block: &[u8; 64]) {
    compress_blocks(chaining_state, std::slice::from_ref(block));
}

#[inline]
fn compress_block_scalar(chaining_state: &mut [u32; 8], block: &[u8; 64]) {
    // 16-word rolling message schedule: keeps the working schedule in 64 bytes
    // instead of 256 bytes and fuses schedule expansion into rounds 16..64.
    let mut schedule = [0u32; 16];
    for (schedule_word, block_word_bytes) in schedule.iter_mut().zip(block.as_chunks::<4>().0) {
        *schedule_word = u32::from_be_bytes(*block_word_bytes);
    }

    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *chaining_state;

    macro_rules! sha256_round {
        ($a:ident, $b:ident, $c:ident, $d:ident, $e:ident, $f:ident, $g:ident, $h:ident, $round_index:expr, $word:expr) => {{
            let big_sigma1 = $e.rotate_right(6) ^ $e.rotate_right(11) ^ $e.rotate_right(25);
            let choose = $g ^ ($e & ($f ^ $g));
            let round_message_sum = $h
                .wrapping_add(big_sigma1)
                .wrapping_add(choose)
                .wrapping_add(ROUND_CONSTANTS[$round_index])
                .wrapping_add($word);
            let big_sigma0 = $a.rotate_right(2) ^ $a.rotate_right(13) ^ $a.rotate_right(22);
            let majority = ($a & ($b | $c)) | ($b & $c);
            let majority_sigma_sum = big_sigma0.wrapping_add(majority);
            $d = $d.wrapping_add(round_message_sum);
            $h = round_message_sum.wrapping_add(majority_sigma_sum);
        }};
    }

    macro_rules! sha256_next_word {
        ($round_index:expr) => {{
            let slot = $round_index & 15;
            let w15 = schedule[($round_index + 1) & 15];
            let w7 = schedule[($round_index + 9) & 15];
            let w2 = schedule[($round_index + 14) & 15];
            let small_sigma0 = w15.rotate_right(7) ^ w15.rotate_right(18) ^ (w15 >> 3);
            let small_sigma1 = w2.rotate_right(17) ^ w2.rotate_right(19) ^ (w2 >> 10);
            let word = schedule[slot]
                .wrapping_add(small_sigma0)
                .wrapping_add(w7)
                .wrapping_add(small_sigma1);
            schedule[slot] = word;
            word
        }};
    }

    for round_group_index in 0..2 {
        let first = round_group_index * 8;
        sha256_round!(a, b, c, d, e, f, g, h, first, schedule[first]);
        sha256_round!(h, a, b, c, d, e, f, g, first + 1, schedule[first + 1]);
        sha256_round!(g, h, a, b, c, d, e, f, first + 2, schedule[first + 2]);
        sha256_round!(f, g, h, a, b, c, d, e, first + 3, schedule[first + 3]);
        sha256_round!(e, f, g, h, a, b, c, d, first + 4, schedule[first + 4]);
        sha256_round!(d, e, f, g, h, a, b, c, first + 5, schedule[first + 5]);
        sha256_round!(c, d, e, f, g, h, a, b, first + 6, schedule[first + 6]);
        sha256_round!(b, c, d, e, f, g, h, a, first + 7, schedule[first + 7]);
    }

    for round_group_index in 2..8 {
        let first = round_group_index * 8;
        let w0 = sha256_next_word!(first);
        sha256_round!(a, b, c, d, e, f, g, h, first, w0);
        let w1 = sha256_next_word!(first + 1);
        sha256_round!(h, a, b, c, d, e, f, g, first + 1, w1);
        let w2 = sha256_next_word!(first + 2);
        sha256_round!(g, h, a, b, c, d, e, f, first + 2, w2);
        let w3 = sha256_next_word!(first + 3);
        sha256_round!(f, g, h, a, b, c, d, e, first + 3, w3);
        let w4 = sha256_next_word!(first + 4);
        sha256_round!(e, f, g, h, a, b, c, d, first + 4, w4);
        let w5 = sha256_next_word!(first + 5);
        sha256_round!(d, e, f, g, h, a, b, c, first + 5, w5);
        let w6 = sha256_next_word!(first + 6);
        sha256_round!(c, d, e, f, g, h, a, b, first + 6, w6);
        let w7 = sha256_next_word!(first + 7);
        sha256_round!(b, c, d, e, f, g, h, a, first + 7, w7);
    }

    chaining_state[0] = chaining_state[0].wrapping_add(a);
    chaining_state[1] = chaining_state[1].wrapping_add(b);
    chaining_state[2] = chaining_state[2].wrapping_add(c);
    chaining_state[3] = chaining_state[3].wrapping_add(d);
    chaining_state[4] = chaining_state[4].wrapping_add(e);
    chaining_state[5] = chaining_state[5].wrapping_add(f);
    chaining_state[6] = chaining_state[6].wrapping_add(g);
    chaining_state[7] = chaining_state[7].wrapping_add(h);
}

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[allow(unsafe_code)]
mod simd {
    use super::ROUND_CONSTANTS;

    #[cfg(target_arch = "aarch64")]
    pub(super) fn try_compress_blocks_aarch64(
        chaining_state: &mut [u32; 8],
        blocks: &[[u8; 64]],
    ) -> bool {
        if std::arch::is_aarch64_feature_detected!("sha2") {
            // SAFETY: runtime feature check confirmed ARMv8 Crypto SHA-2 support.
            unsafe { compress_blocks_aarch64_sha2(chaining_state, blocks) };
            return true;
        }
        false
    }

    #[cfg(target_arch = "aarch64")]
    #[target_feature(enable = "sha2")]
    unsafe fn compress_blocks_aarch64_sha2(chaining_state: &mut [u32; 8], blocks: &[[u8; 64]]) {
        use core::arch::aarch64::{
            uint32x4_t, vaddq_u32, vld1q_u8, vld1q_u32, vreinterpretq_u32_u8, vrev32q_u8,
            vsha256h2q_u32, vsha256hq_u32, vsha256su0q_u32, vsha256su1q_u32, vst1q_u32,
        };
        unsafe {
            let mut state_abcd = vld1q_u32(chaining_state.as_ptr());
            let mut state_efgh = vld1q_u32(chaining_state.as_ptr().add(4));

            macro_rules! load_be_word4 {
                ($ptr:expr) => {
                    vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8($ptr)))
                };
            }

            macro_rules! round4 {
                ($word:expr, $const_offset:expr) => {{
                    let constants = vld1q_u32(ROUND_CONSTANTS.as_ptr().add($const_offset));
                    let added = vaddq_u32($word, constants);
                    let prev_abcd = state_abcd;
                    state_abcd = vsha256hq_u32(state_abcd, state_efgh, added);
                    state_efgh = vsha256h2q_u32(state_efgh, prev_abcd, added);
                }};
            }

            macro_rules! schedule {
                ($target:expr, $prev1:expr, $prev2:expr, $prev3:expr) => {{
                    $target = vsha256su0q_u32($target, $prev1);
                    $target = vsha256su1q_u32($target, $prev2, $prev3);
                }};
            }

            for block in blocks {
                let block_pointer = block.as_ptr();
                let mut w0: uint32x4_t = load_be_word4!(block_pointer);
                let mut w1: uint32x4_t = load_be_word4!(block_pointer.add(16));
                let mut w2: uint32x4_t = load_be_word4!(block_pointer.add(32));
                let mut w3: uint32x4_t = load_be_word4!(block_pointer.add(48));

                let saved_abcd = state_abcd;
                let saved_efgh = state_efgh;

                round4!(w0, 0);
                round4!(w1, 4);
                round4!(w2, 8);
                round4!(w3, 12);

                schedule!(w0, w1, w2, w3);
                round4!(w0, 16);
                schedule!(w1, w2, w3, w0);
                round4!(w1, 20);
                schedule!(w2, w3, w0, w1);
                round4!(w2, 24);
                schedule!(w3, w0, w1, w2);
                round4!(w3, 28);

                schedule!(w0, w1, w2, w3);
                round4!(w0, 32);
                schedule!(w1, w2, w3, w0);
                round4!(w1, 36);
                schedule!(w2, w3, w0, w1);
                round4!(w2, 40);
                schedule!(w3, w0, w1, w2);
                round4!(w3, 44);

                schedule!(w0, w1, w2, w3);
                round4!(w0, 48);
                schedule!(w1, w2, w3, w0);
                round4!(w1, 52);
                schedule!(w2, w3, w0, w1);
                round4!(w2, 56);
                schedule!(w3, w0, w1, w2);
                round4!(w3, 60);

                state_abcd = vaddq_u32(state_abcd, saved_abcd);
                state_efgh = vaddq_u32(state_efgh, saved_efgh);
            }

            vst1q_u32(chaining_state.as_mut_ptr(), state_abcd);
            vst1q_u32(chaining_state.as_mut_ptr().add(4), state_efgh);
        }
    }

    #[cfg(target_arch = "x86_64")]
    pub(super) fn try_compress_blocks_x86_64(
        chaining_state: &mut [u32; 8],
        blocks: &[[u8; 64]],
    ) -> bool {
        if std::is_x86_feature_detected!("sha")
            && std::is_x86_feature_detected!("sse4.1")
            && std::is_x86_feature_detected!("ssse3")
        {
            // SAFETY: runtime feature check confirmed SHA-NI, SSE4.1, and SSSE3 support.
            unsafe { compress_blocks_x86_64_sha(chaining_state, blocks) };
            return true;
        }
        false
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "sha,sse4.1,ssse3")]
    unsafe fn compress_blocks_x86_64_sha(chaining_state: &mut [u32; 8], blocks: &[[u8; 64]]) {
        use core::arch::x86_64::{
            _mm_add_epi32, _mm_alignr_epi8, _mm_blend_epi16, _mm_loadu_si128, _mm_set_epi64x,
            _mm_sha256msg1_epu32, _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32, _mm_shuffle_epi8,
            _mm_shuffle_epi32, _mm_storeu_si128,
        };
        unsafe {
            let bswap_mask = _mm_set_epi64x(
                0x0c0d_0e0f_0809_0a0b_u64 as i64,
                0x0405_0607_0001_0203_u64 as i64,
            );
            let state_low = _mm_loadu_si128(chaining_state.as_ptr().cast());
            let mut state1 = _mm_loadu_si128(chaining_state.as_ptr().add(4).cast());
            let state_low = _mm_shuffle_epi32::<0xB1>(state_low);
            state1 = _mm_shuffle_epi32::<0x1B>(state1);
            let mut state0 = _mm_alignr_epi8::<8>(state_low, state1);
            state1 = _mm_blend_epi16::<0xF0>(state1, state_low);

            macro_rules! round4 {
                ($word:expr, $const_offset:expr) => {{
                    let constants =
                        _mm_loadu_si128(ROUND_CONSTANTS.as_ptr().add($const_offset).cast());
                    let msg = _mm_add_epi32($word, constants);
                    state1 = _mm_sha256rnds2_epu32(state1, state0, msg);
                    let msg_hi = _mm_shuffle_epi32::<0x0E>(msg);
                    state0 = _mm_sha256rnds2_epu32(state0, state1, msg_hi);
                }};
            }

            macro_rules! msg_schedule {
                ($target:expr, $prev1:expr, $prev2:expr, $prev3:expr) => {{
                    $target = _mm_sha256msg1_epu32($target, $prev1);
                    let shifted = _mm_alignr_epi8::<4>($prev3, $prev2);
                    $target = _mm_add_epi32($target, shifted);
                    $target = _mm_sha256msg2_epu32($target, $prev3);
                }};
            }

            for block in blocks {
                let block_pointer = block.as_ptr();
                let saved0 = state0;
                let saved1 = state1;

                let mut msg0 = _mm_shuffle_epi8(_mm_loadu_si128(block_pointer.cast()), bswap_mask);
                let mut msg1 =
                    _mm_shuffle_epi8(_mm_loadu_si128(block_pointer.add(16).cast()), bswap_mask);
                let mut msg2 =
                    _mm_shuffle_epi8(_mm_loadu_si128(block_pointer.add(32).cast()), bswap_mask);
                let mut msg3 =
                    _mm_shuffle_epi8(_mm_loadu_si128(block_pointer.add(48).cast()), bswap_mask);

                round4!(msg0, 0);
                round4!(msg1, 4);
                round4!(msg2, 8);
                round4!(msg3, 12);

                msg_schedule!(msg0, msg1, msg2, msg3);
                round4!(msg0, 16);
                msg_schedule!(msg1, msg2, msg3, msg0);
                round4!(msg1, 20);
                msg_schedule!(msg2, msg3, msg0, msg1);
                round4!(msg2, 24);
                msg_schedule!(msg3, msg0, msg1, msg2);
                round4!(msg3, 28);

                msg_schedule!(msg0, msg1, msg2, msg3);
                round4!(msg0, 32);
                msg_schedule!(msg1, msg2, msg3, msg0);
                round4!(msg1, 36);
                msg_schedule!(msg2, msg3, msg0, msg1);
                round4!(msg2, 40);
                msg_schedule!(msg3, msg0, msg1, msg2);
                round4!(msg3, 44);

                msg_schedule!(msg0, msg1, msg2, msg3);
                round4!(msg0, 48);
                msg_schedule!(msg1, msg2, msg3, msg0);
                round4!(msg1, 52);
                msg_schedule!(msg2, msg3, msg0, msg1);
                round4!(msg2, 56);
                msg_schedule!(msg3, msg0, msg1, msg2);
                round4!(msg3, 60);

                state0 = _mm_add_epi32(state0, saved0);
                state1 = _mm_add_epi32(state1, saved1);
            }

            let out_tmp = _mm_shuffle_epi32::<0x1B>(state0);
            state1 = _mm_shuffle_epi32::<0xB1>(state1);
            let out0 = _mm_blend_epi16::<0xF0>(out_tmp, state1);
            let out1 = _mm_alignr_epi8::<8>(state1, out_tmp);
            _mm_storeu_si128(chaining_state.as_mut_ptr().cast(), out0);
            _mm_storeu_si128(chaining_state.as_mut_ptr().add(4).cast(), out1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scalar_digest(data: &[u8]) -> [u8; 32] {
        let mut state = INITIAL_CHAINING_STATE;
        let (blocks, remainder) = data.as_chunks::<64>();
        for block in blocks {
            compress_block_scalar(&mut state, block);
        }
        let bit_len = (data.len() as u64).wrapping_mul(8);
        let mut tail = [0u8; 64];
        tail[..remainder.len()].copy_from_slice(remainder);
        tail[remainder.len()] = 0x80;
        let mut len = remainder.len() + 1;
        if len > 56 {
            compress_block_scalar(&mut state, &tail);
            tail.fill(0);
            len = 0;
        }
        let _ = len;
        tail[56..64].copy_from_slice(&bit_len.to_be_bytes());
        compress_block_scalar(&mut state, &tail);
        let mut out = [0u8; 32];
        for (dst, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(state) {
            *dst = word.to_be_bytes();
        }
        out
    }

    #[test]
    fn hardware_sha256_matches_scalar_across_lengths_and_streaming() {
        let lengths = [
            0usize, 1, 3, 55, 56, 57, 63, 64, 65, 119, 120, 127, 128, 129, 255, 256, 512, 1024,
            4095, 4096, 16384, 65536, 1_048_576,
        ];
        for len in lengths {
            let payload: Vec<u8> = (0..len)
                .map(|index| ((index.wrapping_mul(131).wrapping_add(17)) & 0xff) as u8)
                .collect();
            let expected = scalar_digest(&payload);
            assert_eq!(
                Sha256::digest(&payload),
                expected,
                "one-shot mismatch at length {len}"
            );
            if len <= 4096 {
                let mut stream = Sha256::new();
                for chunk in payload.chunks(37) {
                    stream.update(chunk);
                }
                assert_eq!(
                    stream.finalize(),
                    expected,
                    "streaming mismatch at length {len}"
                );
            }
        }
    }

    #[test]
    #[ignore = "throughput microbenchmark run explicitly"]
    fn bench_sha256_single_core_throughput() {
        let payload: Vec<u8> = (0usize..(16 * 1024 * 1024))
            .map(|index| ((index.wrapping_mul(31).wrapping_add(7)) & 0xff) as u8)
            .collect();
        // Warm up
        std::hint::black_box(Sha256::digest(&payload[..65536]));
        let iters = 8;
        let t_hw = std::time::Instant::now();
        let mut sink = [0u8; 32];
        for _ in 0..iters {
            sink = Sha256::digest(&payload);
            std::hint::black_box(sink);
        }
        let hw_elapsed = t_hw.elapsed().as_secs_f64();
        let t_sc = std::time::Instant::now();
        let mut sc_sink = [0u8; 32];
        for _ in 0..iters {
            sc_sink = scalar_digest(&payload);
            std::hint::black_box(sc_sink);
        }
        let sc_elapsed = t_sc.elapsed().as_secs_f64();
        assert_eq!(sink, sc_sink);
        let bytes = (payload.len() * iters) as f64;
        let gib = 1024.0 * 1024.0 * 1024.0;
        eprintln!(
            "SHA256_BENCH hw={:.3} GiB/s ({:.1} ms) scalar={:.3} GiB/s ({:.1} ms) speedup={:.2}x",
            (bytes / gib) / hw_elapsed,
            hw_elapsed * 1000.0,
            (bytes / gib) / sc_elapsed,
            sc_elapsed * 1000.0,
            sc_elapsed / hw_elapsed
        );
    }
}
