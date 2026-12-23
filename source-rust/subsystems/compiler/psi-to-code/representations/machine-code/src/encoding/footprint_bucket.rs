// Domain-separated fast storage keys used by `SharedFootprints` to bucket equal decoded footprints for interning.

use super::SelectedFormDecodedFootprint;
use crate::encode_units;
use crate::identity_encoding::encode_views;

const FX_SEED: u64 = 0x517c_c1b7_2722_0a95;
const DOMAIN_SEED: u64 = 0x9e37_79b9_7f4a_7c15;

// Storage key only; no verification check compares this digest, and the encoding carries no content hash.
struct FootprintHasher(u64);

impl FootprintHasher {
    #[inline]
    fn new() -> Self {
        Self(DOMAIN_SEED)
    }

    #[inline]
    fn mix_word(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(FX_SEED);
    }

    #[inline]
    fn finish(self) -> u64 {
        // Final avalanche so high and low bits are well-distributed before slot masking.
        let mut mixed = self.0;
        mixed ^= mixed >> 33;
        mixed = mixed.wrapping_mul(0xff51_afd7_ed55_8ccd);
        mixed ^= mixed >> 33;
        mixed
    }
}

impl selected_instructions::MachineIdentityBytes for FootprintHasher {
    #[inline]
    fn identity_bytes(&mut self, bytes: &[u8]) {
        self.mix_word(bytes.len() as u64);
        let (chunks, remainder) = bytes.as_chunks::<8>();
        for chunk in chunks {
            self.mix_word(u64::from_le_bytes(*chunk));
        }
        if !remainder.is_empty() {
            let mut tail = 0u64;
            for (shift, &byte) in remainder.iter().enumerate() {
                tail |= u64::from(byte) << (shift * 8);
            }
            self.mix_word(tail);
        }
    }
}

// @Volatile: `footprint_bucket` and `footprint_bucket_parts` must feed the exact same
// fields in the exact same order so `intern` and `intern_parts` land in the same bucket.
pub(super) fn footprint_bucket(footprint: &SelectedFormDecodedFootprint) -> u64 {
    let mut hasher = FootprintHasher::new();
    encode_views(&mut hasher, &footprint.register_reads);
    encode_views(&mut hasher, &footprint.register_writes);
    encode_units(&mut hasher, &footprint.implicit_defs);
    encode_units(&mut hasher, &footprint.implicit_clobbers);
    selected_instructions::encode_machine_encoded_effects_identity(&mut hasher, &footprint.encoded);
    hasher.finish()
}

pub(super) fn footprint_bucket_parts(
    register_reads: &[register_model::RegisterViewId],
    register_writes: &[register_model::RegisterViewId],
    encoded: &selected_instructions::MachineEncodedEffects,
) -> u64 {
    let mut hasher = FootprintHasher::new();
    encode_views(&mut hasher, register_reads);
    encode_views(&mut hasher, register_writes);
    encode_units(&mut hasher, &encoded.implicit_unit_defs);
    encode_units(&mut hasher, &encoded.implicit_unit_clobbers);
    selected_instructions::encode_machine_encoded_effects_identity(&mut hasher, encoded);
    hasher.finish()
}
