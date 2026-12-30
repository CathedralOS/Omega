//! Format-neutral final image assembly, relocation application, and evidence
//! digests shared by the ELF, Mach-O, and PE emitters.
//!
//! Byte-encoding helpers live in `wire::codec_bytes` rather than on `image`:
//!
//! ```compile_fail,E0432
//! use image::codec_bytes;
//! ```
// We build the format-neutral final image (`FinalImage`) from an `ObjectPlan` and
// its `RelocationPlan`, apply architecture-specific relocations in place once a
// container backend supplies its chosen virtual section layout
// (`FinalImageLayout`), and emit the strong 32-byte domain-separated BLAKE3
// digests and compact 64-bit FNV-1a reporting fingerprints that downstream
// verifiers replay.
//
// Our symbol handles (`FinalImageSymbolHandle`) deliberately reuse the raw
// `(arena_index, generation)` coordinates of their source `ObjectSymbolHandle`
// without building a secondary hash map. That zero-remap handoff holds because
// `copy_object_symbols` populates a fresh symbol arena in a single pass over the
// object's iteration order, and `copy_object_relocations` downgrades any handle
// that fails `symbols.is_valid` to `Handle::invalid()`. Text and data relocation
// envelopes are intentionally asymmetric: `.text` validates only the
// compiler-encoded prefix because PE and Mach-O append import thunks after
// compiler code, whereas `.data` requires every relocation to be an in-bounds,
// non-overlapping, eight-byte-aligned `Absolute64` slot.

// No container headers are emitted here: `image-elf`, `image-pe`, and
// `image-macho` each wrap `FinalImage` in their own wire format while sharing
// our symbol table, relocation arithmetic, placed region inventories, and
// in-place binary verifier (`obj_verify`).

// Every evidence carrier pairs a strong 32-byte domain-separated digest with a
// compact 64-bit FNV-1a reporting fingerprint. Because compact fingerprints can
// collide, we enforce a `*_report_fingerprint` naming discipline so compact
// coordinates never stand in for strong digests during artifact admission or
// equivalence checks. An import's identity comes only from its normalized
// locator, so object-local symbol spellings never override target-validated
// import identity.

// Downstream consumers: `image-elf`, `image-pe`, `image-macho`, and
// `image-emission` consume `FinalImage`, `apply_relocations`, `OutputBuffer`,
// `place_executable_regions`, and `place_data_regions`. Integration tests for
// data envelopes and relocation rejections live under `tests/`.

#![cfg_attr(not(test), deny(unsafe_code))]
#![deny(clippy::wildcard_enum_match_arm)]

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

// Container writers share the invocation pool used by image layout.
pub use worker_budget;
#[path = "builder/builder.rs"]
mod builder;
#[path = "imports/import_code.rs"]
mod import_code;
#[cfg(test)]
pub(crate) use ::wire::codec_bytes;

mod dirty_buffer;
#[path = "final_image/final_image.rs"]
mod final_image;
pub(crate) use ::wire::digest_encoder;
mod mapped;
mod obj_verify;
pub use mapped::in_image_directory;
mod output;
#[path = "relocation/patch_bytes/patch_bytes.rs"]
mod patch_bytes;

mod region_extent;
#[path = "relocation/relocation_envelope/relocation_envelope.rs"]
mod relocation_envelope;
#[path = "relocation/relocations/relocations.rs"]
mod relocations;
#[path = "relocation/sliding_window.rs"]
mod sliding_window;
#[path = "imports/slot_thunk.rs"]
mod slot_thunk;
mod stream_emit;
mod symbols;
mod unwind_debug;

pub use builder::{FinalImageInput, build_final_image};
pub use dirty_buffer::{DirtyBuffer, DirtyRangeState};
pub use final_image::{
    FinalDataRegion, FinalDataRegionOrigin, FinalExecutableRegion, FinalExecutableRegionOrigin,
    FinalExecutableTextDigest, FinalFunctionUnwind, FinalImage, FinalImageImport,
    FinalImageImportPlan, FinalImageLayout, FinalImageMemory, FinalImageRelocation,
    FinalImageRelocationTable, FinalImageSection, FinalImageSymbol, FinalImageSymbolDigest,
    FinalImageSymbolHandle, FinalInitializedDataDigest, PlacedDataGapBytesDigest,
    PlacedDataRegionBytesDigest, PlacedDataRegionInventory, PlacedDataRegionInventoryDigest,
    PlacedExecutableGapBytesDigest, PlacedExecutableRegion, PlacedExecutableRegionBytesDigest,
    PlacedExecutableRegionInventory, PlacedExecutableRegionInventoryDigest, SectionBytes,
    SharedLibraryExport, StateFootprintEvidenceDigest, final_image_symbol_digest,
    place_data_extent, place_data_regions, place_executable_extent, place_executable_regions,
    validate_placed_data_region_inventory, validate_placed_executable_region_inventory,
    validate_shared_library_exports,
};
pub use obj_verify::{
    ImageVerificationError, VerifiedImageFormat, VerifiedImageSummary, verify_binary_image,
    verify_elf64_image, verify_macho64_image, verify_pe64_image,
};
pub use output::{
    EmittedImageOutput, ExecutableImageOutput, ImageBytes, ImageCommitment, SharedLibraryOutput,
    emitted_direct_executable_output,
};
pub use relocation_envelope::validate_final_text_relocation_envelope;
pub use relocations::{apply_relocations, validate_relative_relocation_target};
pub use sliding_window::{
    RELOC_WINDOW_BYTES, RelocationPatchSite, SlidingWindowStats, patch_relocations_sliding_window,
    patch_relocations_sliding_window_slice,
};
pub use slot_thunk::SlotThunkIsa;
pub use stream_emit::{
    Fixup, FixupKind, FixupSection, ImportTarget, OutputBuffer, relocate_sections,
};
pub use symbols::{
    final_image_entry_symbol, final_image_imports_symbol, final_image_symbol_address,
    final_image_symbol_name,
};
pub use unwind_debug::{LineMapEntry, LineMapTable, UnwindEntry, UnwindTable};

pub fn align_to(value: usize, alignment: usize) -> usize {
    let alignment = alignment.max(1);
    value.div_ceil(alignment) * alignment
}

pub fn align_to_u64(value: u64, alignment: u64) -> u64 {
    let alignment = alignment.max(1);
    value.div_ceil(alignment) * alignment
}

pub(crate) fn layout_error(message: impl Into<String>) -> diagnostics::Diagnostic {
    diagnostics::Diagnostic::error(message)
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod test_allocations;
