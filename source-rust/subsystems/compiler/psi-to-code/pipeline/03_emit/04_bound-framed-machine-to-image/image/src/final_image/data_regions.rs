// Places and replays classified initialized-data and import-slot region inventories with BLAKE3 custody digests.

use crate::region_extent::{ExtentKind, PlacedGap, PlacedRegion, Region};
use crate::{FinalImage, FinalImageLayout};
use diagnostics::Diagnostic;

use super::executable_regions::byte_report_fingerprint;

image_digest!(FinalInitializedDataDigest);
image_digest!(PlacedDataRegionBytesDigest);
image_digest!(PlacedDataGapBytesDigest);
image_digest!(PlacedDataRegionInventoryDigest);

const PLACED_DATA_REGION_BYTES_DOMAIN: &[u8] = b"omega.placed-data-region-bytes.blake3.v1\0";

pub(crate) const DATA: ExtentKind = ExtentKind {
    name: "initialized-data",
    noun: "data",
    whole: "",
    exceeds: |length| format!("exceeds the {length}-byte extent"),
    preceding: "a preceding region",
    extent_domain: b"omega.final-initialized-data.blake3.v1\0",
    region_domain: PLACED_DATA_REGION_BYTES_DOMAIN,
    gap_domain: b"omega.placed-data-gap-bytes.blake3.v1\0",
    inventory_domain: b"omega.placed-data-region-inventory.blake3.v1\0",
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FinalDataRegionOrigin {
    CompilerData,
    ImportBindingSlot,
    AlignmentPadding,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FinalDataRegion {
    pub origin: FinalDataRegionOrigin,
    pub section_offset: usize, // Byte offset within the data extent.
    pub byte_count: usize,     // Must be non-zero and lie within the extent.
    pub symbol: String,        // Owning symbol name (empty for anonymous compiler data or padding).
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlacedDataRegion {
    pub origin: FinalDataRegionOrigin,
    pub section_offset: usize,
    pub address: u64, // `base_address + section_offset` checked against overflow.
    pub byte_count: usize,
    pub byte_digest: PlacedDataRegionBytesDigest, // Domain-separated BLAKE3 digest over the placed slice.
    pub byte_report_fingerprint: u64,             // FNV-1a fingerprint for concise report display.
    pub symbol: String,
}

pub type PlacedDataGap = PlacedGap<PlacedDataGapBytesDigest>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlacedDataRegionInventory {
    pub data_address: u64,
    pub data_byte_count: usize,
    pub data_digest: FinalInitializedDataDigest,
    pub data_report_fingerprint: u64,
    pub inventory_digest: PlacedDataRegionInventoryDigest, // Commits to address, length, regions, and gaps.
    pub inventory_report_fingerprint: u64,
    pub regions: Vec<PlacedDataRegion>, // Sorted, non-overlapping classified spans.
    pub unclassified_gaps: Vec<PlacedDataGap>, // Exact complement of `regions` over `0..data_byte_count`.
}

region_rows!(FinalDataRegion, PlacedDataRegion);

impl PlacedRegion for PlacedDataRegion {
    type Digest = PlacedDataRegionBytesDigest;
    fn address(&self) -> u64 {
        self.address
    }
    fn byte_digest(&self) -> Self::Digest {
        self.byte_digest
    }
    fn byte_report_fingerprint(&self) -> u64 {
        self.byte_report_fingerprint
    }
    // @Volatile: numeric tags feed into the `DATA.inventory_domain` BLAKE3 digest.
    fn origin_tag(&self) -> u8 {
        match self.origin {
            FinalDataRegionOrigin::CompilerData => 1,
            FinalDataRegionOrigin::ImportBindingSlot => 2,
            FinalDataRegionOrigin::AlignmentPadding => 3,
        }
    }
}

impl PlacedDataRegionInventory {
    pub fn empty() -> Self {
        // Cache the canonical empty-extent BLAKE3 digests once across all import-free images.
        static EMPTY_DIGESTS: std::sync::OnceLock<(
            FinalInitializedDataDigest,
            u64,
            PlacedDataRegionInventoryDigest,
            u64,
        )> = std::sync::OnceLock::new();
        let &(data_digest, data_report_fingerprint, inventory_digest, inventory_report_fingerprint) =
            EMPTY_DIGESTS.get_or_init(|| {
                let empty = place_data_extent(&[], Vec::new(), 0, "initialized-data")
                    .expect("an empty initialized-data extent places");
                (
                    empty.data_digest,
                    empty.data_report_fingerprint,
                    empty.inventory_digest,
                    empty.inventory_report_fingerprint,
                )
            });
        Self {
            data_address: 0,
            data_byte_count: 0,
            data_digest,
            data_report_fingerprint,
            inventory_digest,
            inventory_report_fingerprint,
            regions: Vec::new(),
            unclassified_gaps: Vec::new(),
        }
    }
}

pub fn place_data_regions(
    image: &FinalImage,
    layout: FinalImageLayout,
) -> Result<PlacedDataRegionInventory, Diagnostic> {
    let regions = image.data_regions.as_slice();
    let place_borrowed = |region: &FinalDataRegion,
                          address,
                          byte_digest,
                          byte_report_fingerprint| PlacedDataRegion {
        origin: region.origin,
        section_offset: region.section_offset,
        address,
        byte_count: region.byte_count,
        byte_digest,
        byte_report_fingerprint,
        symbol: region.symbol.clone(),
    };
    if regions.is_sorted_by_key(|region| region.section_offset) {
        place_data_extent_iter(
            &image.memory.data,
            regions.iter(),
            layout.data_address,
            "initialized-data",
            place_borrowed,
        )
    } else {
        let mut order: Vec<usize> = (0..regions.len()).collect();
        order.sort_unstable_by_key(|&region_index| {
            (regions[region_index].section_offset, region_index)
        });
        place_data_extent_iter(
            &image.memory.data,
            order.into_iter().map(|region_index| &regions[region_index]),
            layout.data_address,
            "initialized-data",
            place_borrowed,
        )
    }
}

pub fn place_data_extent(
    extent_bytes: &[u8],
    mut regions: Vec<FinalDataRegion>,
    base_address: u64,
    extent_name: &'static str,
) -> Result<PlacedDataRegionInventory, Diagnostic> {
    if !regions.is_sorted_by_key(|region| region.section_offset) {
        regions.sort_by_key(|region| region.section_offset);
    }
    place_data_extent_iter(
        extent_bytes,
        regions,
        base_address,
        extent_name,
        |region, address, byte_digest, byte_report_fingerprint| PlacedDataRegion {
            origin: region.origin,
            section_offset: region.section_offset,
            address,
            byte_count: region.byte_count,
            byte_digest,
            byte_report_fingerprint,
            symbol: region.symbol,
        },
    )
}

fn place_data_extent_iter<R: Region + Send>(
    extent_bytes: &[u8],
    regions: impl IntoIterator<Item = R, IntoIter: ExactSizeIterator> + Send,
    base_address: u64,
    extent_name: &'static str,
    build: impl Fn(R, u64, PlacedDataRegionBytesDigest, u64) -> PlacedDataRegion + Send + Sync,
) -> Result<PlacedDataRegionInventory, Diagnostic> {
    let (placed, (data_digest, data_report_fingerprint)) =
        if worker_budget::current_workers() > 1 && extent_bytes.len() >= 64 * 1024 {
            worker_budget::join(
                || DATA.place_parallel(extent_name, extent_bytes, base_address, regions, build),
                || {
                    worker_budget::join(
                        || DATA.extent_digest(extent_bytes),
                        || byte_report_fingerprint(extent_bytes),
                    )
                },
            )
        } else {
            (
                DATA.place_parallel(extent_name, extent_bytes, base_address, regions, build),
                (
                    DATA.extent_digest(extent_bytes),
                    byte_report_fingerprint(extent_bytes),
                ),
            )
        };
    let (regions, unclassified_gaps) = placed?;
    let (inventory_digest, inventory_report_fingerprint) =
        if worker_budget::current_workers() > 1 && regions.len() >= 256 {
            worker_budget::join(
                || {
                    DATA.inventory_digest(
                        base_address,
                        extent_bytes.len(),
                        data_digest,
                        &regions,
                        &unclassified_gaps,
                    )
                },
                || {
                    crate::region_extent::inventory_report_fingerprint(
                        base_address,
                        extent_bytes.len(),
                        data_report_fingerprint,
                        &regions,
                        &unclassified_gaps,
                    )
                },
            )
        } else {
            (
                DATA.inventory_digest(
                    base_address,
                    extent_bytes.len(),
                    data_digest,
                    &regions,
                    &unclassified_gaps,
                ),
                crate::region_extent::inventory_report_fingerprint(
                    base_address,
                    extent_bytes.len(),
                    data_report_fingerprint,
                    &regions,
                    &unclassified_gaps,
                ),
            )
        };
    Ok(PlacedDataRegionInventory {
        data_address: base_address,
        data_byte_count: extent_bytes.len(),
        data_digest,
        data_report_fingerprint,
        inventory_digest,
        inventory_report_fingerprint,
        regions,
        unclassified_gaps,
    })
}

pub fn validate_placed_data_region_inventory(
    inventory: &PlacedDataRegionInventory,
    final_data_bytes: &[u8],
) -> Result<(), Diagnostic> {
    DATA.replay(
        inventory.data_address,
        inventory.data_byte_count,
        inventory.data_digest,
        inventory.data_report_fingerprint,
        &inventory.regions,
        &inventory.unclassified_gaps,
        inventory.inventory_digest,
        inventory.inventory_report_fingerprint,
        final_data_bytes,
    )
}

#[cfg(test)]
mod tests;
