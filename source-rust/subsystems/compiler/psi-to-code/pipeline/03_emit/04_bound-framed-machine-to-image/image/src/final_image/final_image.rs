// We define `FinalImage` and its section memory, layout, symbol, import, and
// relocation tables alongside the placed executable-region and data-region
// inventories (`PlacedExecutableRegionInventory`, `PlacedDataRegionInventory`).
//
// Placement partitions every byte of final `.text`, `.data`, and writer-owned
// import data into either a classified region or an explicit unclassified gap
// with its own BLAKE3 digest and report fingerprint, so container verifiers
// can replay and prove complete byte custody without trusting the writer.

macro_rules! region_rows {
    ($($row:ty),+) => {$(
        impl Region for $row {
            fn section_offset(&self) -> usize {
                self.section_offset
            }
            fn byte_count(&self) -> usize {
                self.byte_count
            }
            fn symbol(&self) -> &str {
                &self.symbol
            }
        }
    )+};
}

mod data_regions;

mod executable_regions;

mod exports;

pub(crate) use executable_regions::{
    FNV_OFFSET, byte_report_fingerprint, digest_bytes, digest_bytes_parallel, fingerprint_bytes,
};
mod layout;

mod memory;

mod relocations;

mod root;

mod symbols;

pub use data_regions::{
    FinalDataRegion, FinalDataRegionOrigin, FinalInitializedDataDigest, PlacedDataGapBytesDigest,
    PlacedDataRegionBytesDigest, PlacedDataRegionInventory, PlacedDataRegionInventoryDigest,
    place_data_extent, place_data_regions, validate_placed_data_region_inventory,
};
pub use executable_regions::{
    FinalExecutableRegion, FinalExecutableRegionOrigin, FinalExecutableTextDigest,
    PlacedExecutableGapBytesDigest, PlacedExecutableRegion, PlacedExecutableRegionBytesDigest,
    PlacedExecutableRegionInventory, PlacedExecutableRegionInventoryDigest,
    StateFootprintEvidenceDigest, place_executable_extent, place_executable_regions,
    validate_placed_executable_region_inventory,
};
pub use exports::{SharedLibraryExport, validate_shared_library_exports};
pub use layout::FinalImageLayout;
pub use memory::{FinalImageMemory, SectionBytes};
pub use relocations::{FinalImageRelocation, FinalImageRelocationTable};
pub use root::{FinalFunctionUnwind, FinalImage};
pub(crate) use symbols::FinalImageSymbolTable;
pub use symbols::{
    FinalImageImport, FinalImageImportPlan, FinalImageSection, FinalImageSymbol,
    FinalImageSymbolDigest, FinalImageSymbolHandle, final_image_symbol_digest,
};
