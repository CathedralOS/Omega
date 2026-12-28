//! Shared layout fixture for the image integration targets: one canonical
//! text/data/bss address triple the envelope tests patch and replay against.

#![allow(dead_code)]

use image::{FinalImage, FinalImageInput, FinalImageLayout, build_final_image};
use native_object::{
    ObjectPlan, ObjectSymbolHandle, RelocationKind, RelocationOrigin, RelocationPlan,
    RelocationRecord, SectionKind, SectionPlan, SymbolKind, SymbolPlan, SymbolSection,
};
use target::NativeTarget;

pub const TEXT_ADDRESS: u64 = 0x40_0000;
pub const DATA_ADDRESS: u64 = 0x41_0000;
pub const BSS_ADDRESS: u64 = 0x42_0000;

pub fn layout() -> FinalImageLayout {
    FinalImageLayout {
        text_address: TEXT_ADDRESS,
        data_address: DATA_ADDRESS,
        bss_address: BSS_ADDRESS,
    }
}

pub fn instruction_relocation(
    section: SectionKind,
    offset: usize,
    byte_width: usize,
    symbol: ObjectSymbolHandle,
    addend: i64,
    kind: RelocationKind,
) -> RelocationRecord {
    RelocationRecord {
        origin: RelocationOrigin::Instruction {
            function_symbol_handle: ObjectSymbolHandle::invalid(),
            selected_instruction_index: 0,
        },
        section,
        offset,
        byte_width,
        symbol_handle: symbol,
        addend,
        kind,
    }
}

pub fn object_symbol(
    object: &mut ObjectPlan,
    name: &str,
    section: SymbolSection,
    offset: usize,
    size: usize,
    kind: SymbolKind,
) -> ObjectSymbolHandle {
    object.layout.symbols.insert(SymbolPlan {
        name: name.into(),
        section,
        offset,
        size,
        kind,
    })
}

pub fn object_with_text(target: NativeTarget, text_size: usize) -> ObjectPlan {
    let mut object = ObjectPlan::with_capacity(target, 4, 1);
    object.layout.sections.insert(SectionPlan {
        kind: SectionKind::Text,
        size: text_size,
        alignment: 16,
    });
    object
}

pub fn text_entry(object: &mut ObjectPlan) -> ObjectSymbolHandle {
    object_symbol(
        object,
        "entry",
        SymbolSection::Section(SectionKind::Text),
        0,
        8,
        SymbolKind::Function,
    )
}

pub fn data_cell(object: &mut ObjectPlan) -> ObjectSymbolHandle {
    object_symbol(
        object,
        "cell",
        SymbolSection::Section(SectionKind::Data),
        0,
        8,
        SymbolKind::Object,
    )
}

pub fn build_test_image(
    target: NativeTarget,
    object: &ObjectPlan,
    relocations: &RelocationPlan,
    text: &[u8],
    data: &[u8],
) -> FinalImage {
    let mut image = build_final_image(FinalImageInput {
        target,
        import_program: &machine_code::import_code::EncodedImportProgram::empty(target),
        object,
        relocations,
        text_bytes: text,
        data_bytes: data,
    });
    image::test_support::install_imports(&mut image);
    image
}
