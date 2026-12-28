// Places and replays classified `.text` executable-region inventories with BLAKE3 digests and state-footprint commitments.

use std::sync::Arc;

use crate::digest_encoder::DomainDigestEncoder;
use crate::region_extent::{ExtentKind, PlacedGap, PlacedRegion, Region};
use crate::{FinalImage, FinalImageLayout};
use calling_conventions::StateFootprintEvidence;
use diagnostics::Diagnostic;

image_digest!(FinalExecutableTextDigest);
image_digest!(PlacedExecutableRegionBytesDigest);
image_digest!(PlacedExecutableGapBytesDigest);
image_digest!(StateFootprintEvidenceDigest);
image_digest!(PlacedExecutableRegionInventoryDigest);

const TEXT: ExtentKind = ExtentKind {
    name: "executable",
    noun: "text",
    whole: "text ",
    exceeds_prefix: "exceeds .text size ",
    exceeds_suffix: "",
    preceding: "a preceding .text region",
    extent_domain: b"omega.final-executable-text.blake3.v1\0",
    region_domain: b"omega.placed-executable-region-bytes.blake3.v1\0",
    gap_domain: b"omega.placed-executable-gap-bytes.blake3.v1\0",
    // `v2` binds optional `footprint` and `entry_effects` evidence via `digest_more`.
    inventory_domain: b"omega.placed-executable-region-inventory.blake3.v2\0",
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FinalExecutableRegionOrigin {
    CompilerFunction,
    ImportThunk,
    CompilerReadOnlyData,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FinalExecutableRegion {
    pub origin: FinalExecutableRegionOrigin,
    pub section_offset: usize, // Byte offset within `.text`.
    pub byte_count: usize,     // Must be non-zero and lie within `.text`.
    pub symbol: Arc<str>,
    pub footprint: Option<calling_conventions::StateFootprintEvidence>, // Present on import thunks and checked wrappers.
    pub entry_effects: Option<calling_conventions::StateEffectsEvidence>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlacedExecutableRegion {
    pub origin: FinalExecutableRegionOrigin,
    pub section_offset: usize,
    pub address: u64, // `text_address + section_offset` checked against overflow.
    pub byte_count: usize,
    pub byte_digest: PlacedExecutableRegionBytesDigest, // Domain-separated BLAKE3 digest over the placed slice.
    pub byte_report_fingerprint: u64, // FNV-1a fingerprint for concise report display.
    pub symbol: Arc<str>,
    pub footprint: Option<calling_conventions::StateFootprintEvidence>,
    pub entry_effects: Option<calling_conventions::StateEffectsEvidence>,
}

pub type PlacedExecutableGap = PlacedGap<PlacedExecutableGapBytesDigest>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlacedExecutableRegionInventory {
    pub text_address: u64,
    pub text_byte_count: usize,
    pub text_digest: FinalExecutableTextDigest,
    pub text_report_fingerprint: u64,
    pub inventory_digest: PlacedExecutableRegionInventoryDigest, // Commits to address, length, regions, evidence, and gaps.
    pub inventory_report_fingerprint: u64,
    pub regions: Vec<PlacedExecutableRegion>, // Sorted, non-overlapping classified spans.
    pub unclassified_gaps: Vec<PlacedExecutableGap>, // Exact complement of `regions` over `0..text_byte_count`.
}

region_rows!(FinalExecutableRegion, PlacedExecutableRegion);

impl PlacedRegion for PlacedExecutableRegion {
    type Digest = PlacedExecutableRegionBytesDigest;
    fn address(&self) -> u64 {
        self.address
    }
    fn byte_digest(&self) -> Self::Digest {
        self.byte_digest
    }
    fn byte_report_fingerprint(&self) -> u64 {
        self.byte_report_fingerprint
    }
    // @Volatile: numeric tags feed into the `TEXT.inventory_domain` BLAKE3 digest.
    fn origin_tag(&self) -> u8 {
        match self.origin {
            FinalExecutableRegionOrigin::CompilerFunction => 1,
            FinalExecutableRegionOrigin::ImportThunk => 2,
            FinalExecutableRegionOrigin::CompilerReadOnlyData => 3,
        }
    }
    fn digest_more(&self, digest: &mut DomainDigestEncoder) {
        match &self.footprint {
            Some(footprint) => {
                digest.byte(1);
                digest.raw(state_footprint_evidence_digest(footprint).as_bytes());
            }
            None => digest.byte(0),
        }
        match &self.entry_effects {
            Some(effects) => {
                digest.byte(1);
                digest.raw(&state_effects_evidence_digest(effects));
            }
            None => digest.byte(0),
        }
    }
    fn fingerprint_more(&self, hash: &mut u64) {
        match &self.footprint {
            Some(footprint) => {
                fingerprint_bytes(hash, &[1]);
                fingerprint_bytes(hash, &footprint.evidence_report_fingerprint().to_le_bytes());
            }
            None => fingerprint_bytes(hash, &[0]),
        }
        match &self.entry_effects {
            Some(effects) => {
                fingerprint_bytes(hash, &[1]);
                fingerprint_bytes(hash, &state_effects_evidence_digest(effects));
            }
            None => fingerprint_bytes(hash, &[0]),
        }
    }
}

pub fn place_executable_regions(
    image: &FinalImage,
    layout: FinalImageLayout,
) -> Result<PlacedExecutableRegionInventory, Diagnostic> {
    let regions = image.executable_regions.as_slice();
    let place_borrowed =
        |region: &FinalExecutableRegion, address, byte_digest, byte_report_fingerprint| {
            PlacedExecutableRegion {
                origin: region.origin,
                section_offset: region.section_offset,
                address,
                byte_count: region.byte_count,
                byte_digest,
                byte_report_fingerprint,
                symbol: region.symbol.clone(),
                footprint: region.footprint.clone(),
                entry_effects: region.entry_effects.clone(),
            }
        };
    if regions.is_sorted_by_key(|region| region.section_offset) {
        place_executable_extent_iter(
            &image.memory.text,
            regions.iter(),
            layout.text_address,
            place_borrowed,
        )
    } else {
        let mut order: Vec<usize> = (0..regions.len()).collect();
        order.sort_unstable_by_key(|&region_index| {
            (regions[region_index].section_offset, region_index)
        });
        place_executable_extent_iter(
            &image.memory.text,
            order.into_iter().map(|region_index| &regions[region_index]),
            layout.text_address,
            place_borrowed,
        )
    }
}

pub fn place_executable_extent(
    text_bytes: &[u8],
    mut regions: Vec<FinalExecutableRegion>,
    text_address: u64,
) -> Result<PlacedExecutableRegionInventory, Diagnostic> {
    if !regions.is_sorted_by_key(|region| region.section_offset) {
        regions.sort_by_key(|region| region.section_offset);
    }
    place_executable_extent_iter(
        text_bytes,
        regions,
        text_address,
        |region, address, byte_digest, byte_report_fingerprint| PlacedExecutableRegion {
            origin: region.origin,
            section_offset: region.section_offset,
            address,
            byte_count: region.byte_count,
            byte_digest,
            byte_report_fingerprint,
            symbol: region.symbol,
            footprint: region.footprint,
            entry_effects: region.entry_effects,
        },
    )
}

fn place_executable_extent_iter<R: Region + Send>(
    text_bytes: &[u8],
    regions: impl IntoIterator<Item = R, IntoIter: ExactSizeIterator> + Send,
    text_address: u64,
    build: impl Fn(R, u64, PlacedExecutableRegionBytesDigest, u64) -> PlacedExecutableRegion
    + Send
    + Sync,
) -> Result<PlacedExecutableRegionInventory, Diagnostic> {
    let (regions, unclassified_gaps) =
        TEXT.place_parallel("executable", text_bytes, text_address, regions, build)?;
    let (text_digest, text_report_fingerprint) = worker_budget::join(
        || TEXT.extent_digest_parallel(text_bytes),
        || byte_report_fingerprint(text_bytes),
    );
    let (inventory_digest, inventory_report_fingerprint) = worker_budget::join(
        || {
            TEXT.inventory_digest(
                text_address,
                text_bytes.len(),
                text_digest,
                &regions,
                &unclassified_gaps,
            )
        },
        || {
            crate::region_extent::inventory_report_fingerprint(
                text_address,
                text_bytes.len(),
                text_report_fingerprint,
                &regions,
                &unclassified_gaps,
            )
        },
    );
    Ok(PlacedExecutableRegionInventory {
        text_address,
        text_byte_count: text_bytes.len(),
        text_digest,
        text_report_fingerprint,
        inventory_digest,
        inventory_report_fingerprint,
        regions,
        unclassified_gaps,
    })
}

pub fn validate_placed_executable_region_inventory(
    inventory: &PlacedExecutableRegionInventory,
    final_text_bytes: &[u8],
) -> Result<(), Diagnostic> {
    TEXT.replay(
        inventory.text_address,
        inventory.text_byte_count,
        inventory.text_digest,
        inventory.text_report_fingerprint,
        &inventory.regions,
        &inventory.unclassified_gaps,
        inventory.inventory_digest,
        inventory.inventory_report_fingerprint,
        final_text_bytes,
    )
}

pub(crate) fn state_footprint_evidence_digest(
    footprint: &StateFootprintEvidence,
) -> StateFootprintEvidenceDigest {
    let mut digest = DomainDigestEncoder::new(b"omega.state-footprint-evidence.blake3.v1\0");
    digest.u64(footprint.registers().as_slice().len() as u64);
    for register in footprint.registers().as_slice() {
        let (class, index) = register.wire_class_index();
        digest.byte(class);
        digest.raw(&index.to_le_bytes());
    }
    digest.raw(&footprint.machine_state().bits().to_le_bytes());
    StateFootprintEvidenceDigest::from_digest(digest.finish())
}

fn state_effects_evidence_digest(effects: &calling_conventions::StateEffectsEvidence) -> [u8; 32] {
    let mut digest = DomainDigestEncoder::new(b"omega.entry-state-effects.blake3.v1\0");
    digest.raw(state_footprint_evidence_digest(effects.footprint()).as_bytes());
    digest.u64(effects.registers_read().as_slice().len() as u64);
    for register in effects.registers_read().as_slice() {
        let (class, index) = register.wire_class_index();
        digest.byte(class);
        digest.byte(index);
    }
    digest.raw(&effects.clobbered_state().bits().to_le_bytes());
    digest.finish()
}

pub(crate) fn digest_bytes(domain: &[u8], bytes: &[u8]) -> [u8; 32] {
    let mut digest = DomainDigestEncoder::new(domain);
    digest.u64(bytes.len() as u64);
    digest.raw(bytes);
    digest.finish()
}

pub(crate) fn digest_bytes_parallel(domain: &[u8], bytes: &[u8]) -> [u8; 32] {
    use wire::crypto::blake3::{Hasher, hash_full_chunks_range};
    use worker_budget::prelude::*;

    const BLAKE3_CHUNK_LEN: usize = 1024;
    let prefix_len = domain.len().saturating_add(8);
    let workers = worker_budget::current_workers();
    if bytes.len() < 128 * 1024 || prefix_len >= BLAKE3_CHUNK_LEN || workers <= 1 {
        return digest_bytes(domain, bytes);
    }

    // Complete chunk 0 (`domain || len_le || bytes[..first_chunk_body_len]`) directly,
    // then hash all intermediate full 1024-byte chunks in parallel across the worker
    // pool while retaining a non-empty tail (`1..=1024` bytes) for finalization.
    let first_chunk_body_len = BLAKE3_CHUNK_LEN - prefix_len;
    let rest = &bytes[first_chunk_body_len..];
    let full_chunks = (rest.len() - 1) / BLAKE3_CHUNK_LEN;
    if full_chunks < workers * 4 {
        return digest_bytes(domain, bytes);
    }

    let mut hasher = Hasher::new();
    if !domain.is_empty() {
        hasher.update(domain);
    }
    hasher.update(&(bytes.len() as u64).to_le_bytes());
    hasher.update(&bytes[..first_chunk_body_len]);

    let chunks_per_worker = full_chunks.div_ceil(workers);
    let mut chaining_values = vec![[0u32; 8]; full_chunks];
    chaining_values
        .par_chunks_mut(chunks_per_worker)
        .enumerate()
        .for_each(|(slice_index, out_cvs)| {
            let chunk_start = slice_index * chunks_per_worker;
            let byte_start = chunk_start * BLAKE3_CHUNK_LEN;
            let byte_end = byte_start + out_cvs.len() * BLAKE3_CHUNK_LEN;
            hash_full_chunks_range(
                &rest[byte_start..byte_end],
                (1 + chunk_start) as u64,
                out_cvs,
            );
        });
    hasher.add_full_chunk_chaining_values(&chaining_values);
    let tail = &rest[full_chunks * BLAKE3_CHUNK_LEN..];
    hasher.update(tail);
    hasher.finalize().into()
}

pub(crate) fn byte_report_fingerprint(bytes: &[u8]) -> u64 {
    let mut hash = FNV_OFFSET;
    fingerprint_bytes(&mut hash, bytes);
    hash
}

pub(crate) const FNV_OFFSET: u64 = wire::fnv1a::Fnv1a::OFFSET_BASIS;

pub(crate) fn fingerprint_bytes(hash: &mut u64, bytes: &[u8]) {
    let mut fingerprint = wire::fnv1a::Fnv1a::resume(*hash);
    fingerprint.bytes(bytes);
    *hash = fingerprint.finish();
}

#[cfg(test)]
mod parallel_digest_tests {
    use super::{digest_bytes, digest_bytes_parallel};

    #[test]
    fn digest_bytes_parallel_matches_serial_across_chunk_boundaries() {
        let domain = b"omega.final-image.executable-text.blake3.v1\0";
        let prefix = domain.len() + 8;
        let sizes = [
            0usize,
            1,
            1024 - prefix,
            1024 - prefix + 1,
            128 * 1024 - prefix,
            128 * 1024 - prefix + 1,
            128 * 1024,
            256 * 1024 - prefix,
            256 * 1024,
            300_000,
        ];
        for size in sizes {
            let bytes: Vec<u8> = (0..size)
                .map(|index| ((index.wrapping_mul(131) ^ (index >> 7)) & 0xff) as u8)
                .collect();
            let serial = digest_bytes(domain, &bytes);
            let parallel = digest_bytes_parallel(domain, &bytes);
            assert_eq!(
                parallel, serial,
                "parallel digest mismatch for size={size} (prefix={prefix})"
            );
        }
    }
}
