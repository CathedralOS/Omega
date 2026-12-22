// Pure-safe BLAKE3 256-bit hasher mirroring `source/library/core/cryptography/blake3.omg`,
// with single-block/single-chunk fast paths and 4/8-way lane-parallel chunk
// compression across the full 54-level binary Merkle tree (up to 2^64 bytes).

use core::fmt;
use core::ops::Deref;

const OUT_LEN: usize = 32;
const BLOCK_LEN: usize = 64;
const CHUNK_LEN: usize = 1024;

/// Byte length of one BLAKE3 leaf chunk (1024 bytes).
pub const CHUNK_LEN_BYTES: usize = CHUNK_LEN;

const CHUNK_START: u32 = 1 << 0;
const CHUNK_END: u32 = 1 << 1;
const PARENT: u32 = 1 << 2;
const ROOT: u32 = 1 << 3;

const IV: [u32; 8] = [
    0x6A09_E667,
    0xBB67_AE85,
    0x3C6E_F372,
    0xA54F_F53A,
    0x510E_527F,
    0x9B05_688C,
    0x1F83_D9AB,
    0x5BE0_CD19,
];

const MSG_SCHEDULE: [[usize; 16]; 7] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
];

/// A 32-byte BLAKE3 digest.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Hash([u8; OUT_LEN]);

impl Hash {
    /// Returns the raw 32-byte digest.
    #[must_use]
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; OUT_LEN] {
        &self.0
    }

    /// Constructs a `Hash` from raw bytes.
    #[must_use]
    #[inline]
    pub const fn from_bytes(bytes: [u8; OUT_LEN]) -> Self {
        Self(bytes)
    }

    /// Formats the digest as a 64-character lowercase hexadecimal string without heap allocation.
    #[must_use]
    pub fn to_hex(&self) -> HexDigest {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut bytes = [0u8; 64];
        for (byte_index, &digest_byte) in self.0.iter().enumerate() {
            bytes[byte_index * 2] = HEX[(digest_byte >> 4) as usize];
            bytes[byte_index * 2 + 1] = HEX[(digest_byte & 0x0f) as usize];
        }
        HexDigest { bytes }
    }
}

impl From<[u8; OUT_LEN]> for Hash {
    #[inline]
    fn from(bytes: [u8; OUT_LEN]) -> Self {
        Self(bytes)
    }
}

impl From<Hash> for [u8; OUT_LEN] {
    #[inline]
    fn from(hash: Hash) -> Self {
        hash.0
    }
}

impl AsRef<[u8]> for Hash {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl fmt::Display for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.to_hex().as_str())
    }
}

impl fmt::Debug for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Hash(\"{}\")", self.to_hex().as_str())
    }
}

/// Stack-allocated 64-character lowercase hex digest returned by [`Hash::to_hex`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HexDigest {
    bytes: [u8; 64],
}

impl HexDigest {
    #[must_use]
    #[inline]
    pub fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes).expect("hex digest is valid ASCII")
    }
}

impl Deref for HexDigest {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl AsRef<str> for HexDigest {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Display for HexDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl fmt::Debug for HexDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl PartialEq<str> for HexDigest {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for HexDigest {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl PartialEq<String> for HexDigest {
    fn eq(&self, other: &String) -> bool {
        self.as_str() == other.as_str()
    }
}

/// Computes the BLAKE3 256-bit hash of `input` in one call.
#[must_use]
pub fn hash(input: &[u8]) -> Hash {
    if input.len() <= BLOCK_LEN {
        let mut block = [0u8; BLOCK_LEN];
        block[..input.len()].copy_from_slice(input);
        let words = words_from_le_bytes_64(&block);
        let compressed_words = compress_scalar(
            &IV,
            &words,
            0,
            input.len() as u32,
            CHUNK_START | CHUNK_END | ROOT,
        );
        return Hash(le_bytes_from_words_8(&compressed_words));
    }
    if input.len() <= CHUNK_LEN {
        let mut chaining_value = IV;
        let mut offset = 0usize;
        let mut start_flag = CHUNK_START;
        while input.len() - offset > BLOCK_LEN {
            let block: &[u8; BLOCK_LEN] = input[offset..offset + BLOCK_LEN]
                .try_into()
                .expect("full block");
            let words = words_from_le_bytes_64(block);
            chaining_value =
                compress_scalar(&chaining_value, &words, 0, BLOCK_LEN as u32, start_flag);
            start_flag = 0;
            offset += BLOCK_LEN;
        }
        let tail = &input[offset..];
        let mut block = [0u8; BLOCK_LEN];
        block[..tail.len()].copy_from_slice(tail);
        let words = words_from_le_bytes_64(&block);
        let compressed_words = compress_scalar(
            &chaining_value,
            &words,
            0,
            tail.len() as u32,
            start_flag | CHUNK_END | ROOT,
        );
        return Hash(le_bytes_from_words_8(&compressed_words));
    }

    let mut hasher = Hasher::new();
    hasher.update(input);
    hasher.finalize()
}

/// Streaming BLAKE3 256-bit hasher.
#[derive(Clone)]
pub struct Hasher {
    chunk_state: ChunkState, // Active 1024-byte chunk; only flushed once a later byte arrives so `finalize` knows whether it is the root.
    cv_stack: [[u32; 8]; 54], // Pending left-subtree chaining values; 54 levels cover up to 2^54 chunks (2^64 bytes).
    cv_stack_len: u8,         // Active depth in `cv_stack` (<= 54).
}

impl Default for Hasher {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for Hasher {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Hasher")
            .field("chunk_counter", &self.chunk_state.chunk_counter)
            .field("cv_stack_len", &self.cv_stack_len)
            .finish()
    }
}

impl std::io::Write for Hasher {
    #[inline]
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.update(buf);
        Ok(buf.len())
    }

    #[inline]
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

impl Hasher {
    /// Creates a new BLAKE3 hasher.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            chunk_state: ChunkState::new(0),
            cv_stack: [[0u32; 8]; 54],
            cv_stack_len: 0,
        }
    }

    /// Feeds `input` into the running BLAKE3 hash state.
    pub fn update(&mut self, mut input: &[u8]) -> &mut Self {
        if input.is_empty() {
            return self;
        }

        if self.chunk_state.len() > 0 {
            let available_chunk_bytes = CHUNK_LEN - self.chunk_state.len();
            let chunk_fill_byte_count = available_chunk_bytes.min(input.len());
            self.chunk_state.update(&input[..chunk_fill_byte_count]);
            input = &input[chunk_fill_byte_count..];
            if !input.is_empty() {
                let chunk_cv = self.chunk_state.output().chaining_value();
                let total_chunks = self.chunk_state.chunk_counter + 1;
                self.add_chunk_chaining_value(chunk_cv, total_chunks);
                self.chunk_state = ChunkState::new(total_chunks);
            } else {
                return self;
            }
        }

        if input.len() > CHUNK_LEN {
            // Leave at least one byte for `self.chunk_state` so we never emit
            // the final chunk before knowing whether it is also the tree root.
            let full_chunk_count = (input.len() - 1) / CHUNK_LEN;
            let mut processed_chunk_count = 0usize;
            let mut chaining_values = [[0u32; 8]; 8];

            while processed_chunk_count < full_chunk_count {
                let remaining_chunk_count = full_chunk_count - processed_chunk_count;
                let batch_chunk_count = remaining_chunk_count.min(8);
                let batch_bytes = &input[processed_chunk_count * CHUNK_LEN
                    ..(processed_chunk_count + batch_chunk_count) * CHUNK_LEN];
                let batch_start_chunk_counter = self.chunk_state.chunk_counter;
                hash_full_chunks(
                    batch_bytes,
                    batch_start_chunk_counter,
                    &mut chaining_values[..batch_chunk_count],
                );
                for (batch_chunk_index, &chaining_value) in
                    chaining_values[..batch_chunk_count].iter().enumerate()
                {
                    let total_chunks = batch_start_chunk_counter + (batch_chunk_index as u64) + 1;
                    self.add_chunk_chaining_value(chaining_value, total_chunks);
                }
                self.chunk_state =
                    ChunkState::new(batch_start_chunk_counter + batch_chunk_count as u64);
                processed_chunk_count += batch_chunk_count;
            }
            input = &input[full_chunk_count * CHUNK_LEN..];
        }

        if !input.is_empty() {
            self.chunk_state.update(input);
        }
        self
    }

    /// Feeds precomputed chaining values for a contiguous range of full 1024-byte
    /// chunks starting at the current chunk boundary. If the current chunk buffer
    /// is completely full (1024 bytes), it is flushed as a non-root chunk first.
    /// The caller must still supply at least one trailing byte via [`Self::update`]
    /// before calling [`Self::finalize`], because BLAKE3 distinguishes the final
    /// chunk from earlier non-root chunks.
    pub fn add_full_chunk_chaining_values(&mut self, chaining_values: &[[u32; 8]]) {
        if chaining_values.is_empty() {
            return;
        }
        if self.chunk_state.len() == CHUNK_LEN {
            let chunk_cv = self.chunk_state.output().chaining_value();
            let total_chunks = self.chunk_state.chunk_counter + 1;
            self.add_chunk_chaining_value(chunk_cv, total_chunks);
            self.chunk_state = ChunkState::new(total_chunks);
        }
        assert_eq!(
            self.chunk_state.len(),
            0,
            "add_full_chunk_chaining_values requires a chunk boundary"
        );
        let start_chunk_counter = self.chunk_state.chunk_counter;
        for (chunk_offset, &chaining_value) in chaining_values.iter().enumerate() {
            let total_chunks = start_chunk_counter + (chunk_offset as u64) + 1;
            self.add_chunk_chaining_value(chaining_value, total_chunks);
        }
        self.chunk_state = ChunkState::new(start_chunk_counter + chaining_values.len() as u64);
    }

    /// Finalizes the 32-byte BLAKE3 hash without mutating the hasher state.
    #[must_use]
    pub fn finalize(&self) -> Hash {
        let mut output = self.chunk_state.output();
        let mut parent_nodes_remaining = self.cv_stack_len as usize;
        while parent_nodes_remaining > 0 {
            parent_nodes_remaining -= 1;
            output = parent_output(
                self.cv_stack[parent_nodes_remaining],
                output.chaining_value(),
            );
        }
        Hash(output.root_hash_bytes())
    }

    fn push_stack(&mut self, cv: [u32; 8]) {
        self.cv_stack[self.cv_stack_len as usize] = cv;
        self.cv_stack_len += 1;
    }

    fn pop_stack(&mut self) -> [u32; 8] {
        self.cv_stack_len -= 1;
        self.cv_stack[self.cv_stack_len as usize]
    }

    // Each trailing zero bit in `total_chunks` marks a completed power-of-two
    // subtree whose left and right halves can now merge into one parent CV.
    fn add_chunk_chaining_value(&mut self, mut new_cv: [u32; 8], mut total_chunks: u64) {
        while total_chunks & 1 == 0 {
            new_cv = parent_cv(self.pop_stack(), new_cv);
            total_chunks >>= 1;
        }
        self.push_stack(new_cv);
    }
}

#[derive(Clone)]
struct ChunkState {
    cv: [u32; 8],       // Running chaining value across full 64-byte blocks in this chunk.
    chunk_counter: u64, // 0-based index of this 1024-byte chunk in the message.
    block: [u8; BLOCK_LEN], // Staging buffer for the current 64-byte block.
    block_len: u8, // Valid bytes in `block` (0..=64; stays 64 until more bytes arrive so `output()` can set `CHUNK_END`).
    blocks_compressed: u8, // Full blocks already compressed in this chunk (0..=15).
}

impl ChunkState {
    const fn new(chunk_counter: u64) -> Self {
        Self {
            cv: IV,
            chunk_counter,
            block: [0u8; BLOCK_LEN],
            block_len: 0,
            blocks_compressed: 0,
        }
    }

    #[inline]
    const fn len(&self) -> usize {
        BLOCK_LEN * (self.blocks_compressed as usize) + (self.block_len as usize)
    }

    #[inline]
    const fn start_flag(&self) -> u32 {
        if self.blocks_compressed == 0 {
            CHUNK_START
        } else {
            0
        }
    }

    fn update(&mut self, mut input: &[u8]) {
        if input.is_empty() {
            return;
        }

        if self.block_len > 0 {
            if self.block_len as usize == BLOCK_LEN {
                let words = words_from_le_bytes_64(&self.block);
                self.cv = compress_scalar(
                    &self.cv,
                    &words,
                    self.chunk_counter,
                    BLOCK_LEN as u32,
                    self.start_flag(),
                );
                self.blocks_compressed += 1;
                self.block_len = 0;
            } else {
                let block_fill_byte_count = (BLOCK_LEN - self.block_len as usize).min(input.len());
                self.block
                    [self.block_len as usize..self.block_len as usize + block_fill_byte_count]
                    .copy_from_slice(&input[..block_fill_byte_count]);
                self.block_len += block_fill_byte_count as u8;
                input = &input[block_fill_byte_count..];
                if input.is_empty() {
                    return;
                }
                let words = words_from_le_bytes_64(&self.block);
                self.cv = compress_scalar(
                    &self.cv,
                    &words,
                    self.chunk_counter,
                    BLOCK_LEN as u32,
                    self.start_flag(),
                );
                self.blocks_compressed += 1;
                self.block_len = 0;
            }
        }

        while input.len() > BLOCK_LEN {
            let block: &[u8; BLOCK_LEN] = input[..BLOCK_LEN].try_into().expect("full block");
            let words = words_from_le_bytes_64(block);
            self.cv = compress_scalar(
                &self.cv,
                &words,
                self.chunk_counter,
                BLOCK_LEN as u32,
                self.start_flag(),
            );
            self.blocks_compressed += 1;
            input = &input[BLOCK_LEN..];
        }

        self.block[..input.len()].copy_from_slice(input);
        self.block_len = input.len() as u8;
    }

    fn output(&self) -> Output {
        let block_words = if self.block_len as usize == BLOCK_LEN {
            words_from_le_bytes_64(&self.block)
        } else {
            let mut block = [0u8; BLOCK_LEN];
            block[..self.block_len as usize]
                .copy_from_slice(&self.block[..self.block_len as usize]);
            words_from_le_bytes_64(&block)
        };
        Output {
            input_cv: self.cv,
            block_words,
            counter: self.chunk_counter,
            block_len: u32::from(self.block_len),
            flags: self.start_flag() | CHUNK_END,
        }
    }
}

// Deferred final compression for a chunk or parent node so `finalize` can OR
// in `ROOT` at the top of the tree without re-hashing the leaf or parent.
struct Output {
    input_cv: [u32; 8],     // Chaining value entering the final block compression.
    block_words: [u32; 16], // 16 little-endian message words (or two child CVs for a parent node).
    counter: u64,           // Chunk index for leaves; 0 for parent nodes and root finalization.
    block_len: u32,         // Valid byte count in `block_words` (0..=64).
    flags: u32, // Domain flags (`CHUNK_START`, `CHUNK_END`, `PARENT`) before optional `ROOT`.
}

impl Output {
    #[inline]
    fn chaining_value(&self) -> [u32; 8] {
        compress_scalar(
            &self.input_cv,
            &self.block_words,
            self.counter,
            self.block_len,
            self.flags,
        )
    }

    #[inline]
    fn root_hash_bytes(&self) -> [u8; OUT_LEN] {
        let compressed_words = compress_scalar(
            &self.input_cv,
            &self.block_words,
            0,
            self.block_len,
            self.flags | ROOT,
        );
        le_bytes_from_words_8(&compressed_words)
    }
}

#[inline]
fn parent_output(left_cv: [u32; 8], right_cv: [u32; 8]) -> Output {
    let mut block_words = [0u32; 16];
    block_words[..8].copy_from_slice(&left_cv);
    block_words[8..].copy_from_slice(&right_cv);
    Output {
        input_cv: IV,
        block_words,
        counter: 0,
        block_len: BLOCK_LEN as u32,
        flags: PARENT,
    }
}

#[inline]
fn parent_cv(left_cv: [u32; 8], right_cv: [u32; 8]) -> [u32; 8] {
    parent_output(left_cv, right_cv).chaining_value()
}

#[inline(always)]
fn words_from_le_bytes_64(bytes: &[u8; 64]) -> [u32; 16] {
    let mut words = [0u32; 16];
    let (word_byte_chunks, _) = bytes.as_chunks::<4>();
    for (word, word_bytes) in words.iter_mut().zip(word_byte_chunks) {
        *word = u32::from_le_bytes(*word_bytes);
    }
    words
}

#[inline(always)]
fn le_bytes_from_words_8(words: &[u32; 8]) -> [u8; 32] {
    let mut digest_bytes = [0u8; 32];
    for (word_bytes, &word) in digest_bytes.as_chunks_mut::<4>().0.iter_mut().zip(words) {
        *word_bytes = word.to_le_bytes();
    }
    digest_bytes
}

#[inline(always)]
fn g(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(mx);
    state[d] = (state[d] ^ state[a]).rotate_right(16);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(12);
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(my);
    state[d] = (state[d] ^ state[a]).rotate_right(8);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(7);
}

#[inline(always)]
fn round(state: &mut [u32; 16], message_words: &[u32; 16], round_index: usize) {
    let word_schedule = &MSG_SCHEDULE[round_index];
    g(
        state,
        0,
        4,
        8,
        12,
        message_words[word_schedule[0]],
        message_words[word_schedule[1]],
    );
    g(
        state,
        1,
        5,
        9,
        13,
        message_words[word_schedule[2]],
        message_words[word_schedule[3]],
    );
    g(
        state,
        2,
        6,
        10,
        14,
        message_words[word_schedule[4]],
        message_words[word_schedule[5]],
    );
    g(
        state,
        3,
        7,
        11,
        15,
        message_words[word_schedule[6]],
        message_words[word_schedule[7]],
    );
    g(
        state,
        0,
        5,
        10,
        15,
        message_words[word_schedule[8]],
        message_words[word_schedule[9]],
    );
    g(
        state,
        1,
        6,
        11,
        12,
        message_words[word_schedule[10]],
        message_words[word_schedule[11]],
    );
    g(
        state,
        2,
        7,
        8,
        13,
        message_words[word_schedule[12]],
        message_words[word_schedule[13]],
    );
    g(
        state,
        3,
        4,
        9,
        14,
        message_words[word_schedule[14]],
        message_words[word_schedule[15]],
    );
}

#[inline]
fn compress_scalar(
    cv: &[u32; 8],
    block_words: &[u32; 16],
    counter: u64,
    block_len: u32,
    flags: u32,
) -> [u32; 8] {
    let mut state = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len,
        flags,
    ];

    round(&mut state, block_words, 0);
    round(&mut state, block_words, 1);
    round(&mut state, block_words, 2);
    round(&mut state, block_words, 3);
    round(&mut state, block_words, 4);
    round(&mut state, block_words, 5);
    round(&mut state, block_words, 6);

    [
        state[0] ^ state[8],
        state[1] ^ state[9],
        state[2] ^ state[10],
        state[3] ^ state[11],
        state[4] ^ state[12],
        state[5] ^ state[13],
        state[6] ^ state[14],
        state[7] ^ state[15],
    ]
}

fn hash_full_chunk_scalar(chunk: &[u8; CHUNK_LEN], chunk_counter: u64) -> [u32; 8] {
    let mut cv = IV;
    let (blocks, _) = chunk.as_chunks::<BLOCK_LEN>();
    for (block_index, block) in blocks.iter().enumerate() {
        let mut flags = 0u32;
        if block_index == 0 {
            flags |= CHUNK_START;
        }
        if block_index == 15 {
            flags |= CHUNK_END;
        }
        let words = words_from_le_bytes_64(block);
        cv = compress_scalar(&cv, &words, chunk_counter, BLOCK_LEN as u32, flags);
    }
    cv
}

/// Safe lane-parallel chunk compression (auto-vectorizes to SSE2/NEON/AVX2
/// under `opt-level = 3` while keeping `#![forbid(unsafe_code)]`).
#[inline(always)]
fn g_lanes<const LANES: usize>(
    v: &mut [[u32; LANES]; 16],
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    mx: [u32; LANES],
    my: [u32; LANES],
) {
    for lane in 0..LANES {
        v[a][lane] = v[a][lane].wrapping_add(v[b][lane]).wrapping_add(mx[lane]);
        v[d][lane] = (v[d][lane] ^ v[a][lane]).rotate_right(16);
        v[c][lane] = v[c][lane].wrapping_add(v[d][lane]);
        v[b][lane] = (v[b][lane] ^ v[c][lane]).rotate_right(12);
        v[a][lane] = v[a][lane].wrapping_add(v[b][lane]).wrapping_add(my[lane]);
        v[d][lane] = (v[d][lane] ^ v[a][lane]).rotate_right(8);
        v[c][lane] = v[c][lane].wrapping_add(v[d][lane]);
        v[b][lane] = (v[b][lane] ^ v[c][lane]).rotate_right(7);
    }
}

#[inline(always)]
fn round_lanes<const LANES: usize>(
    state_words: &mut [[u32; LANES]; 16],
    message_words: &[[u32; LANES]; 16],
    round_index: usize,
) {
    let schedule = &MSG_SCHEDULE[round_index];
    g_lanes(
        state_words,
        0,
        4,
        8,
        12,
        message_words[schedule[0]],
        message_words[schedule[1]],
    );
    g_lanes(
        state_words,
        1,
        5,
        9,
        13,
        message_words[schedule[2]],
        message_words[schedule[3]],
    );
    g_lanes(
        state_words,
        2,
        6,
        10,
        14,
        message_words[schedule[4]],
        message_words[schedule[5]],
    );
    g_lanes(
        state_words,
        3,
        7,
        11,
        15,
        message_words[schedule[6]],
        message_words[schedule[7]],
    );
    g_lanes(
        state_words,
        0,
        5,
        10,
        15,
        message_words[schedule[8]],
        message_words[schedule[9]],
    );
    g_lanes(
        state_words,
        1,
        6,
        11,
        12,
        message_words[schedule[10]],
        message_words[schedule[11]],
    );
    g_lanes(
        state_words,
        2,
        7,
        8,
        13,
        message_words[schedule[12]],
        message_words[schedule[13]],
    );
    g_lanes(
        state_words,
        3,
        4,
        9,
        14,
        message_words[schedule[14]],
        message_words[schedule[15]],
    );
}

// Transpose `LANES` independent 1024-byte chunks into SoA `[[u32; LANES]; 16]`
// so LLVM can auto-vectorize `g_lanes` across chunks under `opt-level = 3`
// without `unsafe` SIMD intrinsics.
fn hash_lanes_chunks<const LANES: usize>(
    chunks: &[[u8; CHUNK_LEN]; LANES],
    base_counter: u64,
    out_cvs: &mut [[u32; 8]; LANES],
) {
    let mut chaining_words = [
        [IV[0]; LANES],
        [IV[1]; LANES],
        [IV[2]; LANES],
        [IV[3]; LANES],
        [IV[4]; LANES],
        [IV[5]; LANES],
        [IV[6]; LANES],
        [IV[7]; LANES],
    ];
    let mut counter_lo = [0u32; LANES];
    let mut counter_hi = [0u32; LANES];
    for lane in 0..LANES {
        let counter = base_counter + lane as u64;
        counter_lo[lane] = counter as u32;
        counter_hi[lane] = (counter >> 32) as u32;
    }

    for block_index in 0..16usize {
        let block_offset = block_index * BLOCK_LEN;
        let mut message_words = [[0u32; LANES]; 16];
        for (lane, chunk) in chunks.iter().enumerate() {
            let block: &[u8; BLOCK_LEN] = chunk[block_offset..block_offset + BLOCK_LEN]
                .try_into()
                .expect("block");
            let words = words_from_le_bytes_64(block);
            for word_index in 0..16 {
                message_words[word_index][lane] = words[word_index];
            }
        }

        let mut flags = 0u32;
        if block_index == 0 {
            flags |= CHUNK_START;
        }
        if block_index == 15 {
            flags |= CHUNK_END;
        }

        let mut state_words = [
            chaining_words[0],
            chaining_words[1],
            chaining_words[2],
            chaining_words[3],
            chaining_words[4],
            chaining_words[5],
            chaining_words[6],
            chaining_words[7],
            [IV[0]; LANES],
            [IV[1]; LANES],
            [IV[2]; LANES],
            [IV[3]; LANES],
            counter_lo,
            counter_hi,
            [BLOCK_LEN as u32; LANES],
            [flags; LANES],
        ];

        round_lanes(&mut state_words, &message_words, 0);
        round_lanes(&mut state_words, &message_words, 1);
        round_lanes(&mut state_words, &message_words, 2);
        round_lanes(&mut state_words, &message_words, 3);
        round_lanes(&mut state_words, &message_words, 4);
        round_lanes(&mut state_words, &message_words, 5);
        round_lanes(&mut state_words, &message_words, 6);

        for word_index in 0..8 {
            for lane in 0..LANES {
                chaining_words[word_index][lane] =
                    state_words[word_index][lane] ^ state_words[word_index + 8][lane];
            }
        }
    }

    for (lane, output_words) in out_cvs.iter_mut().enumerate() {
        for (word_index, word) in output_words.iter_mut().enumerate() {
            *word = chaining_words[word_index][lane];
        }
    }
}

/// Computes the non-root chaining values for a contiguous slice of full 1024-byte
/// chunks starting at `base_counter`. Safe to invoke across disjoint slices in
/// parallel and then merge in order via [`Hasher::add_full_chunk_chaining_values`].
pub fn hash_full_chunks_range(chunks_bytes: &[u8], base_counter: u64, out_cvs: &mut [[u32; 8]]) {
    assert_eq!(
        chunks_bytes.len(),
        out_cvs.len() * CHUNK_LEN,
        "chunks_bytes length must equal out_cvs.len() * CHUNK_LEN_BYTES"
    );
    hash_full_chunks(chunks_bytes, base_counter, out_cvs);
}

fn hash_full_chunks(chunks_bytes: &[u8], base_counter: u64, out_cvs: &mut [[u32; 8]]) {
    let (chunk_slices, _) = chunks_bytes.as_chunks::<CHUNK_LEN>();
    debug_assert_eq!(chunk_slices.len(), out_cvs.len());

    let mut chunk_index = 0usize;
    while chunk_index + 8 <= chunk_slices.len() {
        let group: &[[u8; CHUNK_LEN]; 8] = chunk_slices[chunk_index..chunk_index + 8]
            .try_into()
            .expect("8 chunks");
        let group_outputs: &mut [[u32; 8]; 8] = (&mut out_cvs[chunk_index..chunk_index + 8])
            .try_into()
            .expect("8 cvs");
        hash_lanes_chunks(group, base_counter + chunk_index as u64, group_outputs);
        chunk_index += 8;
    }
    while chunk_index + 4 <= chunk_slices.len() {
        let group: &[[u8; CHUNK_LEN]; 4] = chunk_slices[chunk_index..chunk_index + 4]
            .try_into()
            .expect("4 chunks");
        let group_outputs: &mut [[u32; 8]; 4] = (&mut out_cvs[chunk_index..chunk_index + 4])
            .try_into()
            .expect("4 cvs");
        hash_lanes_chunks(group, base_counter + chunk_index as u64, group_outputs);
        chunk_index += 4;
    }
    while chunk_index < chunk_slices.len() {
        out_cvs[chunk_index] = hash_full_chunk_scalar(
            &chunk_slices[chunk_index],
            base_counter + chunk_index as u64,
        );
        chunk_index += 1;
    }
}
