use crate::final_image::FinalImage;
use arena::{Arena, Handle};
use native_object::SymbolKind;

image_digest!(FinalImageSymbolDigest);

pub fn final_image_symbol_digest(image: &FinalImage) -> FinalImageSymbolDigest {
    let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
        b"omega.final-image-symbol-table.blake3.v1\0",
    );
    digest.byte(match image.target.architecture {
        target::Architecture::Aarch64 => 1,
        target::Architecture::X86_64 => 2,
        target::Architecture::Wasm32 => 3,
        target::Architecture::Wasm64 => 4,
    });
    digest.byte(match image.target.object_format {
        target::ObjectFormat::Elf => 1,
        target::ObjectFormat::MachO => 2,
        target::ObjectFormat::Coff => 3,
        target::ObjectFormat::WasmModule => 4,
        target::ObjectFormat::WasmComponent => 5,
    });
    digest.u64(image.target.pointer_size as u64);
    digest.u64(image.target.pointer_alignment as u64);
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
    pub entry_symbol: FinalImageSymbolHandle,
    pub symbols: Arena<FinalImageSymbol>,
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
    pub name: String,
    pub section: FinalImageSection,
    pub offset: usize,
    pub size: usize,
    pub kind: SymbolKind,
}

pub type FinalImageSymbolHandle = Handle<FinalImageSymbol>;

impl Default for FinalImageSymbol {
    fn default() -> Self {
        Self {
            name: String::new(),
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
    pub symbol_handle: FinalImageSymbolHandle,
    pub import: FinalImageImportPlan,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum FinalImageImportPlan {
    #[default]
    None,
    Normalized(target::NormalizedImportLocator),
}

#[cfg(test)]
mod tests;
