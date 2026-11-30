use crate::final_image::{
    FinalDataRegion, FinalDataRegionOrigin, FinalExecutableRegion, FinalExecutableRegionOrigin,
    FinalFunctionUnwind, FinalImage, FinalImageImport, FinalImageImportPlan, FinalImageRelocation,
    FinalImageSymbol,
};
use crate::symbols::{final_image_section, final_image_symbol_handle};
use arena::Handle;
use native_object::{ObjectPlan, RelocationPlan, SectionKind, SymbolKind, SymbolSection};

pub(super) fn copy_object_symbols(image: &mut FinalImage, object: &ObjectPlan) {
    image
        .symbol_table
        .symbols
        .insert_many(
            object
                .layout
                .symbols
                .iter()
                .map(|(_, symbol)| FinalImageSymbol {
                    name: symbol.name.clone(),
                    section: final_image_section(symbol.section),
                    offset: symbol.offset,
                    size: symbol.size,
                    kind: symbol.kind,
                }),
        );
}

pub(super) fn copy_object_executable_regions(image: &mut FinalImage, object: &ObjectPlan) {
    image.executable_regions.extend(
        object
            .layout
            .symbols
            .iter()
            .filter(|(_, symbol)| symbol.section == SymbolSection::Section(SectionKind::Text))
            .filter_map(|(_, symbol)| {
                let origin = match symbol.kind {
                    SymbolKind::Function => FinalExecutableRegionOrigin::CompilerFunction,
                    SymbolKind::Object => FinalExecutableRegionOrigin::CompilerReadOnlyData,
                    SymbolKind::Import => return None,
                };
                Some(FinalExecutableRegion {
                    origin,
                    section_offset: symbol.offset,
                    byte_count: symbol.size,
                    symbol: symbol.name.clone(),
                    footprint: None,
                    entry_effects: None,
                })
            }),
    );
}

pub(super) fn copy_object_function_unwinds(image: &mut FinalImage, object: &ObjectPlan) {
    image
        .function_unwinds
        .extend(
            object
                .layout
                .function_unwinds
                .iter()
                .map(|unwind| FinalFunctionUnwind {
                    symbol: final_image_symbol_handle(unwind.symbol),
                    frame: unwind.frame.clone(),
                }),
        );
}

pub(super) fn copy_object_data_regions(image: &mut FinalImage) {
    if image.memory.data.is_empty() {
        return;
    }
    image.data_regions.push(FinalDataRegion {
        origin: FinalDataRegionOrigin::CompilerData,
        section_offset: 0,
        byte_count: image.memory.data.len(),
        symbol: String::new(),
    });
}

pub(super) fn copy_object_imports(image: &mut FinalImage, object: &ObjectPlan) {
    image.symbol_table.imports.insert_many(
        object
            .layout
            .symbols
            .iter()
            .filter(|(_, symbol)| symbol.kind == SymbolKind::Import)
            .map(|(symbol_handle, _)| FinalImageImport {
                symbol_handle: final_image_symbol_handle(symbol_handle),
                import: object
                    .layout
                    .normalized_imports
                    .iter()
                    .find_map(|import| {
                        (import.symbol == symbol_handle)
                            .then(|| FinalImageImportPlan::Normalized(import.locator.clone()))
                    })
                    // Without a normalized row the import keeps no plan,
                    // and every image writer refuses it.
                    .unwrap_or(FinalImageImportPlan::None),
            }),
    );
}

pub(super) fn copy_object_relocations(image: &mut FinalImage, relocations: &RelocationPlan) {
    let symbols = &image.symbol_table.symbols;
    image
        .relocation_table
        .relocations
        .insert_many(relocations.records().map(|(_, relocation)| {
            let symbol_handle = final_image_symbol_handle(relocation.symbol_handle);
            FinalImageRelocation {
                section: final_image_section(native_object::SymbolSection::Section(
                    relocation.section,
                )),
                offset: relocation.offset,
                byte_width: relocation.byte_width,
                symbol_handle: symbol_handle
                    .is_valid()
                    .then_some(symbol_handle)
                    .filter(|handle| symbols.is_valid(*handle))
                    .unwrap_or_else(Handle::invalid),
                addend: relocation.addend,
                kind: relocation.kind,
            }
        }));
}
