// We assemble a format-neutral `FinalImage` from a `FinalImageInput` in one
// deterministic pass: first count import and `.text` symbols and read the
// `.bss` layout so the symbol, import, and relocation arenas can be pre-sized
// up front, then copy symbols, executable regions, function unwinds,
// initialized-data regions, normalized imports, and relocations in lockstep
// with the `ObjectPlan` arena indices.

// Symbol handles translate 1:1 from `ObjectPlan` to `FinalImage` via
// `final_image_symbol_handle`, so every later table (`function_unwinds`,
// `imports`, `relocations`) can remap handles without a second lookup pass.

mod copies;

mod sections;

use crate::final_image::{FinalImage, FinalImageMemory};
use crate::symbols::final_image_symbol_handle;
use native_object::{ObjectPlan, RelocationPlan, SectionKind, SymbolKind, SymbolSection};
use target::NativeTarget;

pub struct FinalImageInput<
    'a,
    Imports = &'a machine_code::import_code::EncodedImportProgram,
    Bytes = &'a [u8],
> {
    pub target: NativeTarget,
    pub import_program: Imports, // Borrowed (`build_final_image`) or owned (`into_image`) encoded import thunks.
    pub object: &'a ObjectPlan,
    pub relocations: &'a RelocationPlan,
    pub text_bytes: Bytes, // Finalized `.text` bytes matching `object` symbol offsets/sizes.
    pub data_bytes: Bytes, // Finalized `.data` bytes before image-level relocation patching.
}

pub fn build_final_image(input: FinalImageInput<'_>) -> FinalImage {
    FinalImageInput {
        target: input.target,
        import_program: input.import_program.clone(),
        object: input.object,
        relocations: input.relocations,
        text_bytes: input.text_bytes,
        data_bytes: input.data_bytes,
    }
    .into_image()
}

impl FinalImageInput<'_, machine_code::import_code::EncodedImportProgram> {
    pub fn into_image(self) -> FinalImage {
        FinalImageInput {
            target: self.target,
            import_program: self.import_program,
            object: self.object,
            relocations: self.relocations,
            text_bytes: std::sync::Arc::new(self.text_bytes.to_owned()),
            data_bytes: std::sync::Arc::new(self.data_bytes.to_owned()),
        }
        .into_shared_image()
    }
}

impl FinalImageInput<'_, machine_code::import_code::EncodedImportProgram, std::sync::Arc<Vec<u8>>> {
    pub fn into_shared_image(self) -> FinalImage {
        let mut import_count = 0usize;
        let mut executable_region_count = 0usize;
        for (_, symbol) in self.object.layout.symbols.iter() {
            if symbol.kind == SymbolKind::Import {
                import_count += 1;
            } else if symbol.section == SymbolSection::Section(SectionKind::Text) {
                executable_region_count += 1;
            }
        }
        let (bss_size, bss_alignment) = sections::bss_layout(self.object);
        let relocation_count = self.relocations.record_count();
        let mut image = FinalImage::with_sections(
            self.target,
            FinalImageMemory {
                text: crate::SectionBytes(self.text_bytes),
                data: crate::SectionBytes(self.data_bytes),
                bss_size,
                bss_alignment,
            },
            final_image_symbol_handle(self.object.layout.entry_symbol),
            self.object.layout.symbols.len(),
            import_count,
            relocation_count,
        );

        image.import_program = self.import_program;
        copies::copy_object_symbols_and_executable_regions(
            &mut image,
            self.object,
            executable_region_count,
        );
        if !self.object.layout.function_unwinds.is_empty() {
            copies::copy_object_function_unwinds(&mut image, self.object);
        }
        copies::copy_object_data_regions(&mut image);
        if import_count > 0 {
            copies::copy_object_imports(&mut image, self.object);
        }
        if relocation_count > 0 {
            copies::copy_object_relocations(&mut image, self.relocations);
        }

        image
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use machine_code::import_code::EncodedImportProgram;
    use native_object::{SectionPlan, SymbolPlan};
    use target::NativeTarget;

    #[test]
    fn builder_copies_bss_layout_and_skips_empty_tables() {
        let target = NativeTarget::linux_x64();
        let mut object = ObjectPlan::with_capacity(target, 2, 2);
        object.layout.sections.insert(SectionPlan {
            kind: SectionKind::Text,
            size: 16,
            alignment: 16,
        });
        object.layout.sections.insert(SectionPlan {
            kind: SectionKind::Bss,
            size: 64,
            alignment: 32,
        });
        let entry = object.layout.symbols.insert(SymbolPlan {
            name: "main".into(),
            section: SymbolSection::Section(SectionKind::Text),
            offset: 0,
            size: 16,
            kind: SymbolKind::Function,
        });
        object.layout.entry_symbol = entry;
        let relocations = RelocationPlan::with_target(target);
        let imports = EncodedImportProgram::empty(target);

        let image = build_final_image(FinalImageInput {
            target,
            import_program: &imports,
            object: &object,
            relocations: &relocations,
            text_bytes: &[0x90; 16],
            data_bytes: &[],
        });
        assert_eq!(image.memory.bss_size, 64);
        assert_eq!(image.memory.bss_alignment, 32);
        assert_eq!(image.symbol_table.symbols.len(), 1);
        assert_eq!(image.symbol_table.imports.len(), 0);
        assert_eq!(image.executable_regions.len(), 1);
        assert_eq!(image.executable_regions[0].symbol.as_ref(), "main");
        assert_eq!(image.relocation_table.relocations.len(), 0);
    }
}
