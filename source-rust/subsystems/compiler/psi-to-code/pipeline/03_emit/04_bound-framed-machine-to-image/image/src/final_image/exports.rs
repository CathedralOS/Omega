// Defines and validates foreign-ABI shared-library export rosters shared by PE, ELF, and Mach-O emitters.

use std::cmp::Ordering;

use native_object::SymbolKind;

use crate::final_image::{FinalImage, FinalImageSection, FinalImageSymbolHandle};

/// One named (or PE ordinal-addressed) foreign-ABI symbol exported by a shared
/// library container (`image-pe`, `image-elf`, or `image-macho`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SharedLibraryExport {
    pub symbol: FinalImageSymbolHandle, // Must name a non-empty `.text` function or `.data` object.
    pub name: Vec<u8>, // NUL-free export name; may be empty only for PE ordinal-only exports.
    pub ordinal: Option<u16>, // 1-based PE export ordinal; rejected when `allow_ordinals` is false.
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
    // Track strict monotonicity during the validation pass so already-sorted
    // export rosters prove uniqueness in O(n) with zero heap allocation; only
    // unsorted rosters allocate and sort a scratch vector below.
    let check_duplicates = exports.len() > 1;
    let mut ordinal_count = 0usize;
    let mut previous_ordinal: Option<u16> = None;
    let mut ordinals_strictly_increasing = true;
    let mut has_adjacent_duplicate_ordinal = false;
    let mut name_count = 0usize;
    let mut previous_name: Option<&[u8]> = None;
    let mut names_strictly_increasing = true;
    let mut has_adjacent_duplicate_name = false;
    for export in exports {
        if let Some(ordinal) = export.ordinal {
            if !allow_ordinals || ordinal == 0 {
                return Err("shared library has unsupported or zero export ordinal");
            }
            if check_duplicates {
                ordinal_count += 1;
                if let Some(previous) = previous_ordinal {
                    match previous.cmp(&ordinal) {
                        Ordering::Less => {}
                        Ordering::Equal => {
                            has_adjacent_duplicate_ordinal = true;
                            ordinals_strictly_increasing = false;
                        }
                        Ordering::Greater => {
                            ordinals_strictly_increasing = false;
                        }
                    }
                }
                previous_ordinal = Some(ordinal);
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
                name_count += 1;
                let current_name = export.name.as_slice();
                if let Some(previous) = previous_name {
                    match previous.cmp(current_name) {
                        Ordering::Less => {}
                        Ordering::Equal => {
                            has_adjacent_duplicate_name = true;
                            names_strictly_increasing = false;
                        }
                        Ordering::Greater => {
                            names_strictly_increasing = false;
                        }
                    }
                }
                previous_name = Some(current_name);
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
    if ordinal_count > 1 && !ordinals_strictly_increasing {
        if has_adjacent_duplicate_ordinal {
            return Err("shared library has duplicate export ordinal");
        }
        let mut ordinals = Vec::with_capacity(ordinal_count);
        for export in exports {
            if let Some(ordinal) = export.ordinal {
                ordinals.push(ordinal);
            }
        }
        ordinals.sort_unstable();
        if ordinals.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("shared library has duplicate export ordinal");
        }
    }
    if name_count > 1 && !names_strictly_increasing {
        if has_adjacent_duplicate_name {
            return Err("shared library has duplicate export name");
        }
        let mut names = Vec::with_capacity(name_count);
        for export in exports {
            if !export.name.is_empty() {
                names.push(export.name.as_slice());
            }
        }
        names.sort_unstable();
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
        image.memory.text = vec![0x90; 16].into();
        image.memory.data = vec![1, 2, 3, 4, 5, 6, 7, 8].into();
        let fn_handle = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "alpha".into(),
            section: FinalImageSection::Text,
            offset: 0,
            size: 16,
            kind: SymbolKind::Function,
        });
        let data_handle = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "table".into(),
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
        let strictly_sorted = [
            SharedLibraryExport {
                symbol: fn_handle,
                name: b"alpha".to_vec(),
                ordinal: Some(1),
            },
            SharedLibraryExport {
                symbol: data_handle,
                name: b"table".to_vec(),
                ordinal: Some(2),
            },
        ];
        assert_eq!(
            validate_shared_library_exports(&image, &strictly_sorted, true),
            Ok(())
        );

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
        assert_eq!(
            validate_shared_library_exports(&image, &dup_ordinal, true),
            Err("shared library has duplicate export ordinal")
        );

        let non_adjacent_dup_ordinal = [
            SharedLibraryExport {
                symbol: fn_handle,
                name: b"alpha".to_vec(),
                ordinal: Some(5),
            },
            SharedLibraryExport {
                symbol: data_handle,
                name: b"beta".to_vec(),
                ordinal: Some(2),
            },
            SharedLibraryExport {
                symbol: fn_handle,
                name: b"gamma".to_vec(),
                ordinal: Some(5),
            },
        ];
        assert_eq!(
            validate_shared_library_exports(&image, &non_adjacent_dup_ordinal, true),
            Err("shared library has duplicate export ordinal")
        );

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
        assert_eq!(
            validate_shared_library_exports(&image, &dup_name, false),
            Err("shared library has duplicate export name")
        );

        let non_adjacent_dup_name = [
            SharedLibraryExport {
                symbol: fn_handle,
                name: b"zeta".to_vec(),
                ordinal: None,
            },
            SharedLibraryExport {
                symbol: data_handle,
                name: b"alpha".to_vec(),
                ordinal: None,
            },
            SharedLibraryExport {
                symbol: fn_handle,
                name: b"zeta".to_vec(),
                ordinal: None,
            },
        ];
        assert_eq!(
            validate_shared_library_exports(&image, &non_adjacent_dup_name, false),
            Err("shared library has duplicate export name")
        );
    }
}
