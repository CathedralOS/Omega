use native_object::SymbolKind;

use crate::final_image::{FinalImage, FinalImageSection, FinalImageSymbolHandle};

/// One named (or PE ordinal-addressed) foreign-ABI symbol exported by a shared
/// library container (`image-pe`, `image-elf`, or `image-macho`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharedLibraryExport {
    pub symbol: FinalImageSymbolHandle,
    pub name: Vec<u8>,
    pub ordinal: Option<u16>,
}

/// Validates a shared library's foreign export roster against `image`.
///
/// Foreign exports may reference complete emitted `.text` functions or
/// initialized `.data` objects (such as immutable `CLayout` / `LayoutStorage`
/// tables). Ambient `.bss` globals, imports, zero-sized symbols, and duplicate
/// names or ordinals are rejected.
pub fn validate_shared_library_exports(
    image: &FinalImage,
    exports: &[SharedLibraryExport],
    allow_ordinals: bool,
) -> Result<(), &'static str> {
    if exports.is_empty() {
        return Err("shared library has no selected exports");
    }
    let check_duplicates = exports.len() > 1;
    let mut ordinals: Vec<u16> = Vec::new();
    let mut names: Vec<&[u8]> = Vec::new();
    if check_duplicates {
        names.reserve(exports.len());
    }
    for export in exports {
        if let Some(ordinal) = export.ordinal {
            if !allow_ordinals || ordinal == 0 {
                return Err("shared library has unsupported or zero export ordinal");
            }
            if check_duplicates {
                ordinals.push(ordinal);
            }
        }
        if export.name.is_empty() {
            if !(allow_ordinals && export.ordinal.is_some()) {
                return Err("shared library export name is empty");
            }
        } else {
            if export.name.contains(&0) {
                return Err("shared library export name contains a NUL byte");
            }
            if check_duplicates {
                names.push(export.name.as_slice());
            }
        }
        if !image.symbol_table.symbols.is_valid(export.symbol) {
            return Err("shared library export references an invalid symbol handle");
        }
        let symbol = image.symbol_table.symbols.get(export.symbol);
        let valid_symbol = match (symbol.kind, symbol.section) {
            (SymbolKind::Function, FinalImageSection::Text) => {
                symbol.size > 0
                    && symbol
                        .offset
                        .checked_add(symbol.size)
                        .is_some_and(|end| end <= image.memory.text.len())
            }
            (SymbolKind::Object, FinalImageSection::Data) => {
                symbol.size > 0
                    && symbol
                        .offset
                        .checked_add(symbol.size)
                        .is_some_and(|end| end <= image.memory.data.len())
            }
            _ => false,
        };
        if !valid_symbol {
            return Err(
                "shared library export is not a complete emitted text function or initialized data object",
            );
        }
    }
    if ordinals.len() > 1 {
        if !ordinals.is_sorted() {
            ordinals.sort_unstable();
        }
        if ordinals.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("shared library has duplicate export ordinal");
        }
    }
    if names.len() > 1 {
        if !names.is_sorted() {
            names.sort_unstable();
        }
        if names.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("shared library has duplicate export name");
        }
    }
    Ok(())
}
