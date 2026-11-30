/*
We build the format-neutral final image (`FinalImage`) from an `ObjectPlan` and
its `RelocationPlan`, apply architecture-specific relocations in place once a
container backend supplies its chosen virtual section layout
(`FinalImageLayout`), and emit the strong SHA-256 and compact FNV-1a evidence
digests that downstream verifiers replay. No container headers are emitted
here: `image-elf`, `image-pe`, and `image-macho` each wrap `FinalImage` in
their own wire format while sharing our symbol table, relocation arithmetic,
and placed region inventories.

Our symbol handles (`FinalImageSymbolHandle`) deliberately reuse the raw
`(arena_index, generation)` coordinates of their source `ObjectSymbolHandle`
without building a secondary hash map. That zero-remap handoff holds because
`copy_object_symbols` populates a fresh symbol arena in a single pass over the
object's iteration order, and `copy_object_relocations` downgrades any handle
that fails `symbols.is_valid` to `Handle::invalid()`. Text and data relocation
envelopes are intentionally asymmetric: `.text` validates only the
compiler-encoded prefix because PE and Mach-O append import thunks after
compiler code, whereas `.data` requires every relocation to be an in-bounds,
non-overlapping, eight-byte-aligned `Absolute64` slot.
*/

/*
Every evidence carrier pairs a strong 32-byte SHA-256 digest over a versioned
domain string with a compact 64-bit FNV-1a reporting fingerprint. Because compact
fingerprints can collide, we enforce a strict `*_report_fingerprint` naming
discipline so compact coordinates never stand in for strong digests during
artifact admission or equivalence checks. An import's identity comes only from
its normalized locator, so object-local symbol spellings never override
target-validated import identity.
*/

/*
`image-elf`, `image-pe`, `image-macho`, and `image-emission` consume
`FinalImage`, `apply_relocations`, `place_executable_regions`, and
`place_data_regions` to produce and verify executable and shared-component
containers.
*/

macro_rules! image_digest {
    ($name:ident) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub struct $name([u8; 32]);

        impl $name {
            pub const fn from_digest(digest: [u8; 32]) -> Self {
                Self(digest)
            }

            pub const fn as_bytes(&self) -> &[u8; 32] {
                &self.0
            }
        }

        impl crate::region_extent::ImageDigest for $name {
            fn from_digest(digest: [u8; 32]) -> Self {
                Self(digest)
            }

            fn as_bytes(&self) -> &[u8; 32] {
                &self.0
            }
        }
    };
}

#[macro_export]
macro_rules! rejection_carrier {
    ($name:ident; $($field:ident: $ty:ty),+ $(,)?) => {
        impl $name {
            pub const fn diagnostic(&self) -> &diagnostics::Diagnostic {
                &self.diagnostic
            }

            pub fn into_parts(self) -> ($($ty,)+ diagnostics::Diagnostic) {
                ($(self.$field,)+ self.diagnostic)
            }
        }

        diagnostics::diagnostic_display!($name);

        impl std::error::Error for $name {}
    };
}

#[cfg(any(test, feature = "test-support"))]
pub mod test_support;

mod builder;
mod import_code;
pub mod codec_bytes {
    pub fn write_u16(bytes: &mut Vec<u8>, value: u16) {
        bytes.extend(value.to_le_bytes());
    }

    pub fn write_u32(bytes: &mut Vec<u8>, value: u32) {
        bytes.extend(value.to_le_bytes());
    }

    pub fn write_u64(bytes: &mut Vec<u8>, value: u64) {
        bytes.extend(value.to_le_bytes());
    }

    #[cfg(test)]
    pub(crate) use ::wire::codec_bytes::patch_encoded;
}

mod final_image;
pub(crate) use ::wire::digest_encoder;
mod output;
mod patch_bytes;

mod region_extent;
mod relocation_envelope;
mod relocations;
mod slot_thunk;
mod symbols;

pub use builder::{FinalImageInput, build_final_image};
pub use final_image::{
    FinalDataRegion, FinalDataRegionOrigin, FinalExecutableRegion, FinalExecutableRegionOrigin,
    FinalExecutableTextDigest, FinalFunctionUnwind, FinalImage, FinalImageImport,
    FinalImageImportPlan, FinalImageLayout, FinalImageMemory, FinalImageRelocation,
    FinalImageRelocationTable, FinalImageSection, FinalImageSymbol, FinalImageSymbolDigest,
    FinalImageSymbolHandle, FinalInitializedDataDigest, PlacedDataGapBytesDigest,
    PlacedDataRegionBytesDigest, PlacedDataRegionInventory, PlacedDataRegionInventoryDigest,
    PlacedExecutableGapBytesDigest, PlacedExecutableRegion, PlacedExecutableRegionBytesDigest,
    PlacedExecutableRegionInventory, PlacedExecutableRegionInventoryDigest,
    StateFootprintEvidenceDigest, final_image_symbol_digest, place_data_extent, place_data_regions,
    place_executable_extent, place_executable_regions, validate_placed_data_region_inventory,
    validate_placed_executable_region_inventory,
};
pub use output::{EmittedImageOutput, ExecutableImageOutput, emitted_direct_executable_output};
pub use relocation_envelope::validate_final_text_relocation_envelope;
pub use relocations::{apply_relocations, validate_relative_relocation_target};
pub use slot_thunk::SlotThunkIsa;
pub use symbols::{
    final_image_entry_symbol, final_image_imports_symbol, final_image_symbol_address,
    final_image_symbol_name,
};

pub fn align_to(value: usize, alignment: usize) -> usize {
    let alignment = alignment.max(1);
    value.div_ceil(alignment) * alignment
}

pub fn align_to_u64(value: u64, alignment: u64) -> u64 {
    let alignment = alignment.max(1);
    value.div_ceil(alignment) * alignment
}

#[cfg(test)]
mod tests;
