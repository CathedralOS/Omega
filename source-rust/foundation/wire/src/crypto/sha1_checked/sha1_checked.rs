//! Collision-checked SHA-1 (SHA-1DC) based on Marc Stevens'
//! `sha1collisiondetection` (MIT) and RustCrypto's `sha1-checked`
//! (MIT OR Apache-2.0), with zero external dependencies and zero `unsafe`.
//!
//! Retained strictly for Git SHA-1 object verification so known SHA-1
//! collision attacks (SHAttered, SHA-MBLES, freestart) are rejected.

mod compress;
mod ubc_check;

const BLOCK_SIZE: usize = 64;
const STATE_LEN: usize = 5;
const INITIAL_CHAINING_STATE: [u32; STATE_LEN] = [
    0x6745_2301,
    0xEFCD_AB89,
    0x98BA_DCFE,
    0x1032_5476,
    0xC3D2_E1F0,
];

/// Internal SHA-1DC collision-detection scratch state.
#[derive(Clone)]
pub(crate) struct DetectionState {
    pub(crate) safe_hash: bool,
    pub(crate) reduced_round_collision: bool,
    pub(crate) ubc_check: bool,
    pub(crate) found_collision: bool,
    pub(crate) ihv1: [u32; STATE_LEN],
    pub(crate) ihv2: [u32; STATE_LEN],
    pub(crate) m1: [u32; 80],
    pub(crate) m2: [u32; 80],
    pub(crate) state_58: [u32; STATE_LEN],
    pub(crate) state_65: [u32; STATE_LEN],
}

impl Default for DetectionState {
    fn default() -> Self {
        Self {
            safe_hash: true,
            reduced_round_collision: false,
            ubc_check: true,
            found_collision: false,
            ihv1: [0; STATE_LEN],
            ihv2: [0; STATE_LEN],
            m1: [0; 80],
            m2: [0; 80],
            state_58: [0; STATE_LEN],
            state_65: [0; STATE_LEN],
        }
    }
}

/// SHA-1 streaming hasher with Marc Stevens collision detection enabled.
#[derive(Clone)]
pub struct Sha1 {
    chaining_state: [u32; STATE_LEN],
    compressed_block_count: u64,
    buffer: [u8; BLOCK_SIZE],
    buffered_byte_count: usize,
    detection: DetectionState,
}

impl Default for Sha1 {
    fn default() -> Self {
        Self::new()
    }
}

impl core::fmt::Debug for Sha1 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Sha1 { .. }")
    }
}

/// Result of finalizing a collision-checked SHA-1 digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CollisionResult {
    /// No collision attack detected.
    Ok([u8; 20]),
    /// Collision attack detected and mitigated into a distinct safe hash.
    Mitigated([u8; 20]),
}

impl CollisionResult {
    /// Returns the 20-byte digest.
    #[must_use]
    pub const fn hash(&self) -> &[u8; 20] {
        match self {
            Self::Ok(digest) | Self::Mitigated(digest) => digest,
        }
    }

    /// Returns `true` when a SHA-1 collision attack was detected.
    #[must_use]
    pub const fn has_collision(&self) -> bool {
        matches!(self, Self::Mitigated(_))
    }
}

impl Sha1 {
    /// Creates a new collision-checked SHA-1 hasher.
    #[must_use]
    pub fn new() -> Self {
        Self {
            chaining_state: INITIAL_CHAINING_STATE,
            compressed_block_count: 0,
            buffer: [0u8; BLOCK_SIZE],
            buffered_byte_count: 0,
            detection: DetectionState::default(),
        }
    }

    /// Feeds bytes into the running SHA-1DC state.
    pub fn update(&mut self, data: impl AsRef<[u8]>) {
        let mut remaining_input = data.as_ref();
        if remaining_input.is_empty() {
            return;
        }

        if self.buffered_byte_count > 0 {
            let buffer_fill_byte_count =
                (BLOCK_SIZE - self.buffered_byte_count).min(remaining_input.len());
            self.buffer
                [self.buffered_byte_count..self.buffered_byte_count + buffer_fill_byte_count]
                .copy_from_slice(&remaining_input[..buffer_fill_byte_count]);
            self.buffered_byte_count += buffer_fill_byte_count;
            remaining_input = &remaining_input[buffer_fill_byte_count..];
            if self.buffered_byte_count == BLOCK_SIZE {
                let completed_block = self.buffer;
                self.compressed_block_count += 1;
                compress::compress(
                    &mut self.chaining_state,
                    &mut self.detection,
                    &[completed_block],
                );
                self.buffered_byte_count = 0;
            }
        }

        let (complete_blocks, trailing_bytes) = remaining_input.as_chunks::<BLOCK_SIZE>();
        if !complete_blocks.is_empty() {
            self.compressed_block_count += complete_blocks.len() as u64;
            compress::compress(
                &mut self.chaining_state,
                &mut self.detection,
                complete_blocks,
            );
        }

        if !trailing_bytes.is_empty() {
            self.buffer[..trailing_bytes.len()].copy_from_slice(trailing_bytes);
            self.buffered_byte_count = trailing_bytes.len();
        }
    }

    /// Finalizes the digest and reports whether a collision attack was detected.
    #[must_use]
    pub fn try_finalize(mut self) -> CollisionResult {
        compress::finalize(
            &mut self.chaining_state,
            (BLOCK_SIZE as u64) * self.compressed_block_count,
            &self.buffer[..self.buffered_byte_count],
            &mut self.detection,
        );

        let mut digest_bytes = [0u8; 20];
        for (digest_word_bytes, chaining_word) in digest_bytes
            .as_chunks_mut::<4>()
            .0
            .iter_mut()
            .zip(self.chaining_state)
        {
            *digest_word_bytes = chaining_word.to_be_bytes();
        }

        if self.detection.found_collision {
            CollisionResult::Mitigated(digest_bytes)
        } else {
            CollisionResult::Ok(digest_bytes)
        }
    }
}
