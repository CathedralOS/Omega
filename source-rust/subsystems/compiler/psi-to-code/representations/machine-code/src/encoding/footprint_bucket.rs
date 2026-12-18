// Domain-separated FNV-1a storage keys used by `SharedFootprints` to bucket equal decoded footprints for interning.

use super::SelectedFormDecodedFootprint;
use crate::encode_units;
use crate::identity_encoding::encode_views;

// Storage key only; no verification check compares this digest, and the encoding carries no content hash.
struct FootprintHasher(wire::fnv1a::Fnv1a);

impl FootprintHasher {
    fn new() -> Self {
        let mut hasher = wire::fnv1a::Fnv1a::new();
        hasher.bytes_terminated(b"omega.selected-form-decoded-footprint.storage.v1", 0);
        Self(hasher)
    }

    fn finish(self) -> u64 {
        self.0.finish()
    }
}

impl selected_instructions::MachineIdentityBytes for FootprintHasher {
    #[inline]
    fn identity_bytes(&mut self, bytes: &[u8]) {
        self.0.bytes(bytes);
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
