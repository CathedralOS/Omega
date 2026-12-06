/*
We assemble a `FinalImage` from a `FinalImageInput` by pre-sizing the symbol,
import, and relocation arenas and copying the object plan's symbols, executable
regions, initialized-data regions, normalized imports, and relocation records in a single deterministic pass.
*/

mod copies;

mod sections;

use crate::final_image::{FinalImage, FinalImageMemory};
use crate::symbols::final_image_symbol_handle;
use native_object::{ObjectPlan, RelocationPlan, SectionKind, SymbolKind};
use target::NativeTarget;

pub struct FinalImageInput<'a, Imports = &'a machine_code::import_code::EncodedImportProgram> {
    pub target: NativeTarget,
    pub import_program: Imports,
    pub object: &'a ObjectPlan,
    pub relocations: &'a RelocationPlan,
    pub text_bytes: &'a [u8],
    pub data_bytes: &'a [u8],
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
        let import_count = self
            .object
            .layout
            .symbols
            .iter()
            .filter(|(_, symbol)| symbol.kind == SymbolKind::Import)
            .count();
        let mut image = FinalImage::with_capacity(
            self.target,
            FinalImageMemory {
                text: self.text_bytes.to_vec(),
                data: self.data_bytes.to_vec(),
                bss_size: sections::section_size(self.object, SectionKind::Bss),
                bss_alignment: sections::section_alignment(self.object, SectionKind::Bss),
            },
            final_image_symbol_handle(self.object.layout.entry_symbol),
            self.object.layout.symbols.len(),
            import_count,
            self.relocations.record_count(),
        );

        image.import_program = self.import_program;
        copies::copy_object_symbols(&mut image, self.object);
        copies::copy_object_executable_regions(&mut image, self.object);
        copies::copy_object_function_unwinds(&mut image, self.object);
        copies::copy_object_data_regions(&mut image);
        copies::copy_object_imports(&mut image, self.object);
        copies::copy_object_relocations(&mut image, self.relocations);

        image
    }
}
