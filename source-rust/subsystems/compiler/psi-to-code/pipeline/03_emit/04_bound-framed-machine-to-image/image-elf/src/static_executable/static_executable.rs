// We emit static `ET_EXEC` ELF64 executables (`emit_elf_executable`) for Linux
// x86-64, AArch64, and RISC-V (LP64D via `emit_riscv64_executable`). Each image
// contains a 64-byte ELF header, two `PT_LOAD` program headers (`.text` and
// `.data`/`.bss` anchored at `IMAGE_BASE = 0x400000`), and zero section headers;
// image-local relocations are applied directly into `OutputBuffer`.

// Scope boundary: static emission fails closed before mutating the image if any
// referenced dynamic import is present (versioned foreign or component), because
// dynamic linking requires a target-owned `PT_INTERP` plan and routes through
// `dynamic_executable`.

use diagnostics::Diagnostic;
use image::{
    ExecutableImageOutput, FinalImage, OutputBuffer, PlacedDataRegionInventory, place_data_extent,
    place_executable_extent,
};

mod headers;

mod layout;

mod sections;

use crate::image_elf::entry_symbol::elf_entry_address;
use crate::image_elf::imports::{ElfImportLocator, canonical_referenced_imports};
use headers::{write_data_program_header, write_elf_header, write_text_program_header};
use sections::plan_elf_sections;

const EM_X86_64: u16 = 62;
const EM_AARCH64: u16 = 183;
const EM_RISCV: u16 = 243;
// The scalar encoder emits only 32-bit instructions. No compressed relocations
// or linker relaxation are needed, so EF_RISCV_RVC remains clear.
const EF_RISCV_FLOAT_ABI_DOUBLE: u32 = 0x4;

/// The register backend fixes up code and inline constants as a single
/// PC-relative block. Moving it into PT_LOAD preserves every displacement.
pub fn emit_riscv64_executable(text: Vec<u8>) -> Result<ExecutableImageOutput, Diagnostic> {
    // Encodings ending in 11 are at least 32 bits. A low five-bit 11111
    // prefix denotes a longer instruction, outside the scalar encoder.
    if text.len() < 4 || text[0] & 3 != 3 || text[0] & 0x1f == 0x1f {
        return Err(
            Diagnostic::error("RISC-V entry requires a complete 32-bit instruction")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed),
        );
    }
    let mut image = FinalImage::with_capacity(
        target::NativeTarget::linux_riscv64(),
        image::FinalImageMemory {
            text,
            ..Default::default()
        },
        image::FinalImageSymbolHandle::invalid(),
        1,
        0,
        0,
    );
    image.symbol_table.entry_symbol = image.symbol_table.symbols.insert(image::FinalImageSymbol {
        name: "_start".into(),
        section: image::FinalImageSection::Text,
        offset: 0,
        size: 4,
        kind: native_object::SymbolKind::Function,
    });
    emit_elf_executable(image)
}

pub fn emit_elf_executable(image: FinalImage) -> Result<ExecutableImageOutput, Diagnostic> {
    let (machine, format) = match (image.target.object_format, image.target.architecture) {
        (target::ObjectFormat::Elf, target::Architecture::Aarch64) => {
            (EM_AARCH64, "elf64-aarch64-executable")
        }
        (target::ObjectFormat::Elf, target::Architecture::X86_64) => {
            (EM_X86_64, "elf64-x86-64-executable")
        }
        (target::ObjectFormat::Elf, target::Architecture::Riscv64) => {
            (EM_RISCV, "elf64-riscv64-executable")
        }
        _ => {
            return Err(Diagnostic::error(format!(
                "ELF64 executable emission cannot supply an image whose target is {:?}",
                image.target,
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed));
        }
    };
    let imports = canonical_referenced_imports(&image)?;
    if let Some(import) = imports.first() {
        let message = match &import.locator {
            ElfImportLocator::Component { locator, .. } => format!(
                "component ELF image {} requires the selected loader and separate-image publication; static emission cannot resolve this slot",
                locator.image_filename(),
            ),
            ElfImportLocator::Versioned {
                target_profile,
                locator_digest,
                object,
                symbol,
                version,
            } => format!(
                "versioned ELF foreign locator digest 0x{locator_digest:x} for target `{}` reached final emission with object {}, symbol {}, version {}, and {} exact relocation site(s); runnable dynamic ELF emission remains fail-closed before image mutation because no target-owned ELF loader plan carries the exact PT_INTERP bytes",
                target_profile.target_name(),
                hex_bytes(object),
                hex_bytes(symbol),
                hex_bytes(version),
                import.relocations.len(),
            ),
        };
        return Err(Diagnostic::error(message)
            .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed));
    }
    let sections = plan_elf_sections(&image)?;
    let layout = sections.final_image_layout();
    let entry_address = elf_entry_address(&image, sections.text_address)?;

    let text = sections.text_offset..sections.text_offset + image.memory.text.len();
    let has_data = !image.memory.data.is_empty();
    let data = if has_data {
        sections.data_offset..sections.data_offset + image.memory.data.len()
    } else {
        text.end..text.end
    };
    let final_len = if has_data { data.end } else { text.end };
    let mut output =
        OutputBuffer::with_capacity(final_len, image.relocation_table.relocations.len());
    write_elf_header(
        &mut output,
        machine,
        entry_address,
        sections.text_offset,
        sections.data_offset,
    );
    write_text_program_header(
        &mut output,
        sections.text_offset,
        text.len(),
        sections.page_size,
    );
    write_data_program_header(
        &mut output,
        sections.data_offset,
        sections.data_address,
        data.len(),
        sections.data_memory_size,
        sections.page_size,
    );
    output.pad_to(sections.text_offset);
    output.write_bytes(&image.memory.text);
    if has_data {
        output.pad_to(data.start);
        output.write_bytes(&image.memory.data);
    }
    output.record_final_image_relocations(
        &image,
        &layout,
        text.start,
        data.start,
        "ELF direct image",
    )?;
    output.apply_fixups(
        image.target.architecture,
        [0, text.start, data.start],
        [0, layout.text_address, layout.data_address],
        "ELF direct image",
    )?;
    let executable_regions = place_executable_extent(
        &output.as_bytes()[text.clone()],
        image.executable_regions,
        layout.text_address,
    )?;
    let data_regions = place_data_extent(
        &output.as_bytes()[data.clone()],
        image.data_regions,
        layout.data_address,
        "initialized-data",
    )?;
    let bytes = output.into_image_bytes();
    let text_bytes = text.len();
    let data_bytes = data.len();
    Ok(ExecutableImageOutput {
        final_image_layout: layout,
        final_text_bytes: bytes.slice(text),
        final_data_bytes: bytes.slice(data),
        final_import_data_bytes: Vec::new(),
        bytes,
        file_name: "omega-program".to_owned(),
        format: format.to_owned(),
        text_bytes,
        data_bytes,
        bss_bytes: image.memory.bss_size,
        symbols: image.symbol_table.symbols.len(),
        imports: image.symbol_table.imports.len(),
        relocations: image.relocation_table.relocations.len(),
        executable_regions,
        data_regions,
        import_data_regions: PlacedDataRegionInventory::empty(),
    })
}

fn hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut rendered = String::with_capacity(bytes.len().saturating_mul(2).saturating_add(2));
    rendered.push_str("0x");
    for &byte in bytes {
        rendered.push(HEX[(byte >> 4) as usize] as char);
        rendered.push(HEX[(byte & 0x0f) as usize] as char);
    }
    rendered
}

#[cfg(test)]
mod tests;
