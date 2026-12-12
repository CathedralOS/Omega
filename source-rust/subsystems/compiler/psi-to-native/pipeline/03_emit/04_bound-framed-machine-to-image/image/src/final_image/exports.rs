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
    for export in exports {
        if let Some(ordinal) = export.ordinal {
            if !allow_ordinals || ordinal == 0 {
                return Err("shared library has unsupported or zero export ordinal");
            }
            if check_duplicates {
                if ordinals.is_empty() {
                    ordinals.reserve(exports.len());
                }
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
                if names.is_empty() {
                    names.reserve(exports.len());
                }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::final_image::FinalImageSymbol;

    fn sample_image() -> (FinalImage, FinalImageSymbolHandle, FinalImageSymbolHandle) {
        let mut image = FinalImage::default();
        image.memory.text = vec![0x90; 16];
        image.memory.data = vec![1, 2, 3, 4, 5, 6, 7, 8];
        let fn_handle = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "alpha".to_owned(),
            section: FinalImageSection::Text,
            offset: 0,
            size: 16,
            kind: SymbolKind::Function,
        });
        let data_handle = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "table".to_owned(),
            section: FinalImageSection::Data,
            offset: 0,
            size: 8,
            kind: SymbolKind::Object,
        });
        (image, fn_handle, data_handle)
    }

    #[test]
    fn shared_library_export_validation_enforces_ordinals_names_and_duplicates() {
        let (image, fn_handle, data_handle) = sample_image();
        let ordinal_only = [
            SharedLibraryExport {
                symbol: fn_handle,
                name: Vec::new(),
                ordinal: Some(2),
            },
            SharedLibraryExport {
                symbol: data_handle,
                name: Vec::new(),
                ordinal: Some(1),
            },
        ];
        assert_eq!(
            validate_shared_library_exports(&image, &ordinal_only, true),
            Ok(())
        );
        assert!(validate_shared_library_exports(&image, &ordinal_only, false).is_err());

        let dup_ordinal = [
            SharedLibraryExport {
                symbol: fn_handle,
                name: Vec::new(),
                ordinal: Some(4),
            },
            SharedLibraryExport {
                symbol: data_handle,
                name: Vec::new(),
                ordinal: Some(4),
            },
        ];
        assert!(validate_shared_library_exports(&image, &dup_ordinal, true).is_err());

        let dup_name = [
            SharedLibraryExport {
                symbol: fn_handle,
                name: b"same".to_vec(),
                ordinal: None,
            },
            SharedLibraryExport {
                symbol: data_handle,
                name: b"same".to_vec(),
                ordinal: None,
            },
        ];
        assert!(validate_shared_library_exports(&image, &dup_name, false).is_err());
    }
}
