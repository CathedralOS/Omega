// Arena-backed symbol and import tables plus the domain-separated BLAKE3 symbol-table digest.

use crate::final_image::FinalImage;
use arena::{Arena, Handle};
use native_object::SymbolKind;

image_digest!(FinalImageSymbolDigest);

pub fn final_image_symbol_digest(image: &FinalImage) -> FinalImageSymbolDigest {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
        b"omega.final-image-symbol-table.blake3.v1\0",
    );
    digest.raw(&image.target.wire_identity_bytes());
    digest_handle(&mut digest, image.symbol_table.entry_symbol);
    digest.u64(image.symbol_table.symbols.len() as u64);
    for (handle, symbol) in image.symbol_table.symbols.iter() {
        digest_handle(&mut digest, handle);
        digest.u64(symbol.name.len() as u64);
        digest.raw(symbol.name.as_bytes());
        let mut meta = [0u8; 18];
        meta[0] = match symbol.section {
            FinalImageSection::Text => 1,
            FinalImageSection::Data => 2,
            FinalImageSection::Bss => 3,
            FinalImageSection::None => 0,
        };
        meta[1..9].copy_from_slice(&(symbol.offset as u64).to_le_bytes());
        meta[9..17].copy_from_slice(&(symbol.size as u64).to_le_bytes());
        meta[17] = match symbol.kind {
            SymbolKind::Function => 1,
            SymbolKind::Import => 2,
            SymbolKind::Object => 3,
        };
        digest.raw(&meta);
    }
    FinalImageSymbolDigest::from_digest(digest.finish())
}

// Encode `is_valid()` alongside raw `(arena_index, generation)` so an invalid
// handle cannot alias a valid handle that happens to share zeroed coordinates.
fn digest_handle(
    digest: &mut crate::digest_encoder::DomainDigestEncoder,
    handle: FinalImageSymbolHandle,
) {
    let mut bytes = [0u8; 17];
    bytes[0] = u8::from(handle.is_valid());
    bytes[1..9].copy_from_slice(&u64::from(handle.arena_index()).to_le_bytes());
    bytes[9..17].copy_from_slice(&u64::from(handle.generation()).to_le_bytes());
    digest.raw(&bytes);
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FinalImageSymbolTable {
    pub entry_symbol: FinalImageSymbolHandle, // Entry-point symbol; `Handle::invalid()` for libraries without an entry.
    pub symbols: Arena<FinalImageSymbol>, // Populated 1:1 with `ObjectPlan::layout.symbols` so raw handles stay valid without remapping.
    pub imports: Arena<FinalImageImport>,
}

impl FinalImageSymbolTable {
    pub(crate) fn symbol(&self, handle: FinalImageSymbolHandle) -> Option<&FinalImageSymbol> {
        self.symbols
            .is_valid(handle)
            .then(|| self.symbols.get(handle))
    }

    pub fn with_capacity(
        entry_symbol: FinalImageSymbolHandle,
        symbol_capacity: usize,
        import_capacity: usize,
    ) -> Self {
        Self {
            entry_symbol,
            symbols: Arena::with_capacity(symbol_capacity),
            imports: Arena::with_capacity(import_capacity),
        }
    }
}

impl Default for FinalImageSymbolTable {
    fn default() -> Self {
        Self::with_capacity(Handle::invalid(), 0, 0)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FinalImageSymbol {
    pub name: std::sync::Arc<str>,
    pub section: FinalImageSection, // `None` for unresolved imports until a container writer installs a thunk in `.text`.
    pub offset: usize,              // Byte offset within `section`.
    pub size: usize,                // Byte extent within `section`.
    pub kind: SymbolKind,
}

pub type FinalImageSymbolHandle = Handle<FinalImageSymbol>;

impl Default for FinalImageSymbol {
    fn default() -> Self {
        Self {
            name: std::sync::Arc::from(""),
            section: FinalImageSection::None,
            offset: 0,
            size: 0,
            kind: SymbolKind::Object,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum FinalImageSection {
    Text,
    Data,
    Bss,
    #[default]
    None,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FinalImageImport {
    pub symbol_handle: FinalImageSymbolHandle, // Must point to a valid row in `FinalImageSymbolTable::symbols`.
    pub import: FinalImageImportPlan, // Physical import identity; takes precedence over `symbol.name`.
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum FinalImageImportPlan {
    #[default]
    None,
    Normalized(target::NormalizedImportLocator),
}

#[cfg(test)]
mod tests;
