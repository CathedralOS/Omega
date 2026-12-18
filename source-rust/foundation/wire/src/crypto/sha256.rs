// Pure-safe FIPS 180-4 SHA-256 streaming hasher for externally mandated
// commitments (Mach-O `LC_CODE_SIGNATURE`, Git SHA-256 objects, bundled store
// keys).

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
        for complete_block in complete_blocks {
            compress_block(&mut self.state, complete_block);
        }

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
fn compress_block(chaining_state: &mut [u32; 8], block: &[u8; 64]) {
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
