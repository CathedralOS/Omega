/*
Interning buckets for decoded footprints (`omega.selected-form-decoded-footprint.storage.v1`).

`SharedFootprints` keys equal footprints to one shared row through this digest so cloned
encodings share immutable footprints. The digest is a storage key only; no check compares it,
and the encoding itself carries no content hash.
*/

use super::SelectedFormDecodedFootprint;
use crate::encode_units;
use crate::identity_encoding::encode_views;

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
