// Arena-backed relocation table and per-site relocation records carried on `FinalImage`.

use arena::{Arena, Handle};
use native_object::RelocationKind;

use crate::final_image::{FinalImageSection, FinalImageSymbolHandle};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FinalImageRelocationTable {
    pub relocations: Arena<FinalImageRelocation>,
}

impl FinalImageRelocationTable {
    pub fn with_capacity(relocation_capacity: usize) -> Self {
        Self {
            relocations: Arena::with_capacity(relocation_capacity),
        }
    }
}

impl Default for FinalImageRelocationTable {
    fn default() -> Self {
        Self::with_capacity(0)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FinalImageRelocation {
    pub section: FinalImageSection, // Section whose bytes this relocation patches.
    pub offset: usize,              // Byte offset from the start of `section`.
    pub byte_width: usize, // Width of the patched field in bytes; checked against `relocation_field_geometry`.
    pub symbol_handle: FinalImageSymbolHandle, // Target symbol; `Handle::invalid()` if the source handle failed validation.
    pub addend: i64, // Signed byte offset added to the resolved symbol address.
    pub kind: RelocationKind,
}

impl Default for FinalImageRelocation {
    fn default() -> Self {
        Self {
            section: FinalImageSection::Text,
            offset: 0,
            byte_width: 0,
            symbol_handle: Handle::invalid(),
            addend: 0,
            kind: RelocationKind::Aarch64Branch26,
        }
    }
}
