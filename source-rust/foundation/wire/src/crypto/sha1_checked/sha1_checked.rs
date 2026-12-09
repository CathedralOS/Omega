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
const INITIAL_H: [u32; STATE_LEN] = [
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
    h: [u32; STATE_LEN],
    block_count: u64,
    buffer: [u8; BLOCK_SIZE],
    buffer_len: usize,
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
            h: INITIAL_H,
            block_count: 0,
            buffer: [0u8; BLOCK_SIZE],
            buffer_len: 0,
            detection: DetectionState::default(),
        }
    }

    /// Feeds bytes into the running SHA-1DC state.
    pub fn update(&mut self, data: impl AsRef<[u8]>) {
        let mut input = data.as_ref();
        if input.is_empty() {
            return;
        }

        if self.buffer_len > 0 {
            let take = (BLOCK_SIZE - self.buffer_len).min(input.len());
            self.buffer[self.buffer_len..self.buffer_len + take].copy_from_slice(&input[..take]);
            self.buffer_len += take;
            input = &input[take..];
            if self.buffer_len == BLOCK_SIZE {
                let block = self.buffer;
                self.block_count += 1;
                compress::compress(&mut self.h, &mut self.detection, &[block]);
                self.buffer_len = 0;
            }
        }

        let (blocks, remainder) = input.as_chunks::<BLOCK_SIZE>();
        if !blocks.is_empty() {
            self.block_count += blocks.len() as u64;
            compress::compress(&mut self.h, &mut self.detection, blocks);
        }

        if !remainder.is_empty() {
            self.buffer[..remainder.len()].copy_from_slice(remainder);
            self.buffer_len = remainder.len();
        }
    }

    /// Finalizes the digest and reports whether a collision attack was detected.
    #[must_use]
    pub fn try_finalize(mut self) -> CollisionResult {
        compress::finalize(
            &mut self.h,
            (BLOCK_SIZE as u64) * self.block_count,
            &self.buffer[..self.buffer_len],
            &mut self.detection,
        );

        let mut out = [0u8; 20];
        for (chunk, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(self.h) {
            *chunk = word.to_be_bytes();
        }

        if self.detection.found_collision {
            CollisionResult::Mitigated(out)
        } else {
            CollisionResult::Ok(out)
        }
    }
}
