/*
We extract canonical referenced ELF import requests (`ElfImportRequest`) from a
`FinalImage`. We validate the import rows, then return an `ElfImportRequest`
for each import with a relocation. Each request retains the symbol handle,
locator and consuming relocations.
*/

use diagnostics::Diagnostic;
use image::{
    FinalImage, FinalImageImportPlan, FinalImageRelocation, FinalImageSection,
    FinalImageSymbolHandle,
};
use native_object::SymbolKind;
use target::{ForeignLocatorCandidate, NormalizedImportLocator, TargetProfile};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ElfImportLocator {
    Component {
        locator: target::NormalizedComponentLocator,
        object: Vec<u8>,
        symbol: Vec<u8>,
    },
    Versioned {
        target_profile: TargetProfile,
        compatibility_report_identity: u64,
        object: Vec<u8>,
        symbol: Vec<u8>,
        version: Vec<u8>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ElfImportRequest {
    pub(crate) symbol_handle: FinalImageSymbolHandle,
    pub(crate) locator: ElfImportLocator,
    pub(crate) relocations: Vec<FinalImageRelocation>,
}

pub(crate) fn canonical_referenced_imports(
    image: &FinalImage,
) -> Result<Vec<ElfImportRequest>, Diagnostic> {
    let imports = &image.symbol_table.imports;
    let symbols = &image.symbol_table.symbols;
    let mut requests = Vec::with_capacity(imports.len());
    let max_valid_slot = imports
        .iter()
        .filter(|&(_, import)| symbols.is_valid(import.symbol_handle))
        .map(|(_, import)| import.symbol_handle.arena_index() as usize)
        .max();
    let mut row_by_slot = match max_valid_slot {
        Some(max_slot) => vec![usize::MAX; max_slot + 1],
        None => Vec::new(),
    };
    let mut normalized_imports: Vec<(u64, FinalImageSymbolHandle, &NormalizedImportLocator)> =
        Vec::with_capacity(imports.len());

    for (row, (_, import)) in imports.iter().enumerate() {
        let symbol = symbols
            .is_valid(import.symbol_handle)
            .then(|| symbols.get(import.symbol_handle))
            .ok_or_else(|| {
                Diagnostic::error("ELF final image import names an invalid symbol handle")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
            })?;
        let slot = import.symbol_handle.arena_index() as usize;
        if row_by_slot[slot] != usize::MAX {
            return Err(Diagnostic::error(
                "ELF final image retains duplicate import rows for one symbol handle",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed));
        }
        row_by_slot[slot] = row;
        if symbol.kind != SymbolKind::Import
            || symbol.section != FinalImageSection::None
            || symbol.offset != 0
            || symbol.size != 0
        {
            return Err(Diagnostic::error(format!(
                "ELF import `{}` is not an unresolved zero-width import symbol",
                symbol.name
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed));
        }
        let locator = match &import.import {
            FinalImageImportPlan::Normalized(locator) => {
                let normalized = match locator {
                    NormalizedImportLocator::Foreign(foreign) => {
                        let ForeignLocatorCandidate::ElfVersioned {
                            object,
                            symbol,
                            version,
                        } = foreign.locator()
                        else {
                            return Err(Diagnostic::error(
                                "normalized non-ELF foreign locator reached ELF image planning",
                            )
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ElfImageEmissionFailed,
                            ));
                        };
                        ElfImportLocator::Versioned {
                            target_profile: foreign.target(),
                            compatibility_report_identity: foreign
                                .non_authoritative_compatibility_fingerprint(),
                            object: object.clone(),
                            symbol: symbol.clone(),
                            version: version.clone(),
                        }
                    }
                    NormalizedImportLocator::Component(component) => {
                        let filename = component.image_filename();
                        let mut object = Vec::with_capacity(8 + filename.len());
                        object.extend_from_slice(b"$ORIGIN/");
                        object.extend_from_slice(filename.as_bytes());
                        ElfImportLocator::Component {
                            locator: component.clone(),
                            object,
                            symbol: component.export_symbol().into_bytes(),
                        }
                    }
                };
                if locator.target().native_target() != image.target
                    || !matches!(
                        locator.target(),
                        TargetProfile::LinuxArm64 | TargetProfile::LinuxX64
                    )
                {
                    return Err(Diagnostic::error(format!(
                        "versioned ELF foreign locator 0x{:016x} targets `{}` but ELF image planning targets {:?}",
                        locator.non_authoritative_compatibility_fingerprint(),
                        locator.target().target_name(),
                        image.target,
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed));
                }
                let identity = locator.non_authoritative_compatibility_fingerprint();
                normalized_imports.push((identity, import.symbol_handle, locator));
                normalized
            }
            FinalImageImportPlan::None => {
                return Err(Diagnostic::error(format!(
                    "ELF import `{}` has no retained physical import plan",
                    symbol.name
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed));
            }
        };

        requests.push(ElfImportRequest {
            symbol_handle: import.symbol_handle,
            locator,
            relocations: Vec::new(),
        });
    }

    if normalized_imports.len() > 1 {
        if !normalized_imports.is_sorted_by_key(|&(identity, _, _)| identity) {
            normalized_imports.sort_by_key(|&(identity, _, _)| identity);
        }
        for pair in normalized_imports.windows(2) {
            let (identity, earlier_handle, earlier_locator) = pair[0];
            let (next_identity, later_handle, later_locator) = pair[1];
            if identity == next_identity {
                let detail = if earlier_locator == later_locator {
                    "the same exact locator is attached to more than one import symbol"
                } else {
                    "distinct locators collide on one normalized identity"
                };
                return Err(Diagnostic::error(format!(
                    "ELF normalized import identity 0x{identity:016x} is ambiguous between symbol handles {earlier_handle:?} and {later_handle:?}: {detail}",
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed));
            }
        }
    }

    for (_, relocation) in image.relocation_table.relocations.iter() {
        if !symbols.is_valid(relocation.symbol_handle) {
            continue;
        }
        let symbol = symbols.get(relocation.symbol_handle);
        if symbol.kind == SymbolKind::Import {
            let row = row_by_slot
                .get(relocation.symbol_handle.arena_index() as usize)
                .copied()
                .filter(|&row| row != usize::MAX)
                .ok_or_else(|| {
                    Diagnostic::error(format!(
                        "ELF relocation references import `{}` without one exact import row",
                        symbol.name
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
                })?;
            requests[row].relocations.push(relocation.clone());
        }
    }
    requests.retain(|request| !request.relocations.is_empty());
    Ok(requests)
}

#[cfg(test)]
mod tests;
