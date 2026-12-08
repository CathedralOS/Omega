/*
Step 3 of the dynamic ELF pipeline: assemble deterministic ELF64 executable bytes
from the Step 1 layout plan and Step 2 resolved sections/relocations, wrap the
result in `ValidatedElfDynamicExecutable`, and expose `emit_elf_dynamic_executable`.
*/

use crate::image_elf::bytes::{write_u16, write_u32, write_u64};
use crate::image_elf::constants::{
    ELF_HEADER_SIZE, ELF64_SECTION_HEADER_SIZE, PROGRAM_HEADER_SIZE, SECTION_COUNT,
};
use crate::image_elf::dynamic_layout::{
    COMPLETE_SECTION_NAME_TABLE, DYNAMIC_PROGRAM_HEADER_COUNT, DynamicLayoutPlan,
    DynamicSectionIndex, SECTION_NAME_TABLE_INDEX, plan_dynamic_layout, require,
};
use crate::image_elf::dynamic_relocation::{ResolvedDynamicRelocations, resolve_dynamic_relocations};
use diagnostics::Diagnostic;
use image::{ExecutableImageOutput, FinalImage, place_data_extent, place_executable_extent};
use target::{NormalizedElfInterpreterPlan, TargetProfile};

const ET_EXEC: u16 = 2;
const EM_X86_64: u16 = 62;
const EM_AARCH64: u16 = 183;
const EV_CURRENT: u32 = 1;

#[derive(Debug)]
#[must_use = "admitted dynamic ELF retains exact final-image and byte custody"]
pub struct ValidatedElfDynamicExecutable<Output = ExecutableImageOutput> {
    image: FinalImage,
    output: Output,
}

impl<Output> ValidatedElfDynamicExecutable<Output> {
    pub const fn image(&self) -> &FinalImage {
        &self.image
    }

    pub const fn output(&self) -> &Output {
        &self.output
    }

    pub fn into_parts(self) -> (FinalImage, Output) {
        (self.image, self.output)
    }
}

impl ValidatedElfDynamicExecutable {
    pub fn into_emitted(self) -> ValidatedElfDynamicExecutable<image::EmittedImageOutput> {
        let (image, output) = self.into_parts();
        ValidatedElfDynamicExecutable {
            image,
            output: image::emitted_direct_executable_output(output),
        }
    }
}

#[derive(Debug)]
#[must_use = "dynamic ELF emission failure retains the exact failing owner"]
pub enum ElfDynamicExecutableEmissionError {
    LayoutPlanning {
        image: FinalImage,
        interpreter: NormalizedElfInterpreterPlan,
        diagnostic: Diagnostic,
    },
    RelocationResolution {
        image: FinalImage,
        interpreter: NormalizedElfInterpreterPlan,
        diagnostic: Diagnostic,
    },
    ByteEmission {
        image: FinalImage,
        interpreter: NormalizedElfInterpreterPlan,
        diagnostic: Diagnostic,
    },
}

impl ElfDynamicExecutableEmissionError {
    pub const fn stage(&self) -> &'static str {
        match self {
            Self::LayoutPlanning { .. } => "layout-planning",
            Self::RelocationResolution { .. } => "relocation-resolution",
            Self::ByteEmission { .. } => "byte-emission",
        }
    }

    pub const fn diagnostic(&self) -> &Diagnostic {
        match self {
            Self::LayoutPlanning { diagnostic, .. }
            | Self::RelocationResolution { diagnostic, .. }
            | Self::ByteEmission { diagnostic, .. } => diagnostic,
        }
    }

    pub fn into_parts(self) -> (FinalImage, NormalizedElfInterpreterPlan, Diagnostic) {
        match self {
            Self::LayoutPlanning {
                image,
                interpreter,
                diagnostic,
            }
            | Self::RelocationResolution {
                image,
                interpreter,
                diagnostic,
            }
            | Self::ByteEmission {
                image,
                interpreter,
                diagnostic,
            } => (image, interpreter, diagnostic),
        }
    }
}

impl std::fmt::Display for ElfDynamicExecutableEmissionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "dynamic ELF {}: {}",
            self.stage(),
            self.diagnostic()
        )
    }
}

impl std::error::Error for ElfDynamicExecutableEmissionError {}

/// Emit a dynamically linked ELF64 executable using the three-step direct builder:
/// 1. Plan sections, program headers, and virtual/file layout (`plan_dynamic_layout`).
/// 2. Build dynamic tables and resolve image-local, GOT/PLT, and RELA relocations
///    (`resolve_dynamic_relocations`).
/// 3. Emit deterministic ELF64 bytes (`emit_dynamic_bytes`).
pub fn emit_elf_dynamic_executable(
    mut image: FinalImage,
    interpreter: NormalizedElfInterpreterPlan,
) -> Result<ValidatedElfDynamicExecutable, Box<ElfDynamicExecutableEmissionError>> {
    let plan = match plan_dynamic_layout(&image, &interpreter) {
        Ok(plan) => plan,
        Err(diagnostic) => {
            return Err(Box::new(
                ElfDynamicExecutableEmissionError::LayoutPlanning {
                    image,
                    interpreter,
                    diagnostic,
                },
            ));
        }
    };

    let resolved = match resolve_dynamic_relocations(&image, &plan) {
        Ok(resolved) => resolved,
        Err(diagnostic) => {
            return Err(Box::new(
                ElfDynamicExecutableEmissionError::RelocationResolution {
                    image,
                    interpreter,
                    diagnostic,
                },
            ));
        }
    };

    let output = match emit_dynamic_bytes(&mut image, &plan, resolved) {
        Ok(output) => output,
        Err(diagnostic) => {
            return Err(Box::new(ElfDynamicExecutableEmissionError::ByteEmission {
                image,
                interpreter,
                diagnostic,
            }));
        }
    };

    Ok(ValidatedElfDynamicExecutable { image, output })
}

fn emit_dynamic_bytes(
    image: &mut FinalImage,
    plan: &DynamicLayoutPlan,
    resolved: ResolvedDynamicRelocations,
) -> Result<ExecutableImageOutput, Diagnostic> {
    let (machine, format) = match plan.target {
        TargetProfile::LinuxX64 => (EM_X86_64, "elf64-x86-64-dynamic-executable"),
        TargetProfile::LinuxArm64 => (EM_AARCH64, "elf64-aarch64-dynamic-executable"),
        _ => {
            return Err(Diagnostic::error(
                "dynamic ELF emission requires an exact Linux x86-64 or AArch64 target",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed));
        }
    };

    let executable_regions = place_executable_extent(
        &resolved.text_bytes,
        image.executable_regions.clone(),
        plan.image_layout.text_address,
    )?;
    let data_regions = place_data_extent(
        &resolved.data_bytes,
        image.data_regions.clone(),
        plan.image_layout.data_address,
        "initialized-data",
    )?;

    let mut bytes = vec![0u8; plan.total_file_size];
    // Header, text, data, each section and the section header table.
    let mut fragments = Vec::with_capacity(plan.sections.len() + 4);

    let mut header_prefix =
        Vec::with_capacity(ELF_HEADER_SIZE + PROGRAM_HEADER_SIZE * DYNAMIC_PROGRAM_HEADER_COUNT);
    header_prefix.extend([0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0]);
    header_prefix.extend([0; 7]);
    write_u16(&mut header_prefix, ET_EXEC);
    write_u16(&mut header_prefix, machine);
    write_u32(&mut header_prefix, EV_CURRENT);
    write_u64(&mut header_prefix, plan.entry_address);
    write_u64(&mut header_prefix, ELF_HEADER_SIZE as u64);
    write_u64(&mut header_prefix, plan.section_header_table_file_offset);
    write_u32(&mut header_prefix, 0);
    write_u16(&mut header_prefix, ELF_HEADER_SIZE as u16);
    write_u16(&mut header_prefix, PROGRAM_HEADER_SIZE as u16);
    write_u16(&mut header_prefix, DYNAMIC_PROGRAM_HEADER_COUNT as u16);
    write_u16(&mut header_prefix, ELF64_SECTION_HEADER_SIZE as u16);
    write_u16(&mut header_prefix, SECTION_COUNT as u16);
    write_u16(&mut header_prefix, SECTION_NAME_TABLE_INDEX);
    for phdr in &plan.program_headers {
        write_u32(&mut header_prefix, phdr.segment_type);
        write_u32(&mut header_prefix, phdr.flags);
        write_u64(&mut header_prefix, phdr.file_offset);
        write_u64(&mut header_prefix, phdr.virtual_address);
        write_u64(&mut header_prefix, phdr.physical_address);
        write_u64(&mut header_prefix, phdr.file_size);
        write_u64(&mut header_prefix, phdr.memory_size);
        write_u64(&mut header_prefix, phdr.alignment);
    }
    write_fragment(&mut bytes, &mut fragments, 0, &header_prefix)?;

    let text = write_fragment(
        &mut bytes,
        &mut fragments,
        plan.text_file_offset,
        &resolved.text_bytes,
    )?;
    let data = write_fragment(
        &mut bytes,
        &mut fragments,
        plan.data_file_offset,
        &resolved.data_bytes,
    )?;

    for section in &plan.sections {
        if section.index == 0 {
            continue;
        }
        let payload: &[u8] = match section.index {
            x if x == DynamicSectionIndex::Interpreter as u32 => &plan.tables.interpreter,
            x if x == DynamicSectionIndex::DynamicString as u32 => &plan.tables.dynstr,
            x if x == DynamicSectionIndex::DynamicSymbol as u32 => &plan.tables.dynsym,
            x if x == DynamicSectionIndex::SystemVHash as u32 => &plan.tables.sysv_hash,
            x if x == DynamicSectionIndex::GnuSymbolVersion as u32 => &plan.tables.versym,
            x if x == DynamicSectionIndex::GnuVersionRequirement as u32 => &plan.tables.verneed,
            x if x == DynamicSectionIndex::GnuHash as u32 => &plan.tables.gnu_hash,
            x if x == DynamicSectionIndex::ProcedureLinkage as u32 => &resolved.plt_bytes,
            x if x == DynamicSectionIndex::ProcedureGot as u32 => &resolved.got_plt_bytes,
            x if x == DynamicSectionIndex::ProcedureRelocation as u32 => &resolved.rela_plt_bytes,
            x if x == DynamicSectionIndex::GeneralRelocation as u32 => &resolved.rela_dyn_bytes,
            x if x == DynamicSectionIndex::DynamicTable as u32 => &resolved.dynamic_bytes,
            x if x == DynamicSectionIndex::SectionNameTable as u32 => COMPLETE_SECTION_NAME_TABLE,
            _ => unreachable!("closed 14-section ELF roster"),
        };
        require(
            payload.len() as u64 == section.byte_size,
            "dynamic ELF section payload size drifted from layout plan",
        )?;
        write_fragment(&mut bytes, &mut fragments, section.file_offset, payload)?;
    }

    let mut shdr_table = Vec::with_capacity(SECTION_COUNT * ELF64_SECTION_HEADER_SIZE);
    for section in &plan.sections {
        write_u32(&mut shdr_table, section.name_offset);
        write_u32(&mut shdr_table, section.section_type);
        write_u64(&mut shdr_table, section.flags);
        write_u64(&mut shdr_table, section.virtual_address);
        write_u64(&mut shdr_table, section.file_offset);
        write_u64(&mut shdr_table, section.byte_size);
        write_u32(&mut shdr_table, section.link);
        write_u32(&mut shdr_table, section.info);
        write_u64(&mut shdr_table, section.alignment);
        write_u64(&mut shdr_table, section.entry_size);
    }
    write_fragment(
        &mut bytes,
        &mut fragments,
        plan.section_header_table_file_offset,
        &shdr_table,
    )?;
    require_disjoint_fragments(&mut fragments)?;

    // Keep the relocated image for replay and borrow the published sections from the container.
    let bytes = image::ImageBytes::from(bytes);
    image.memory.text = resolved.text_bytes;
    image.memory.data = resolved.data_bytes;
    Ok(ExecutableImageOutput {
        final_image_layout: plan.image_layout,
        final_text_bytes: bytes.slice(text),
        final_data_bytes: bytes.slice(data),
        final_import_data_bytes: resolved.got_plt_bytes,
        bytes,
        file_name: "omega-program".to_owned(),
        format: format.to_owned(),
        text_bytes: image.memory.text.len(),
        data_bytes: image.memory.data.len(),
        bss_bytes: image.memory.bss_size,
        symbols: image.symbol_table.symbols.len(),
        imports: image.symbol_table.imports.len(),
        relocations: image.relocation_table.relocations.len(),
        executable_regions,
        data_regions,
        import_data_regions: resolved.import_data_regions,
    })
}

/// Copy one fragment into the file and record its file range for the overlap
/// check. An empty fragment occupies no bytes, so it records nothing.
fn write_fragment(
    file: &mut [u8],
    fragments: &mut Vec<std::ops::Range<usize>>,
    file_offset: u64,
    bytes: &[u8],
) -> Result<std::ops::Range<usize>, Diagnostic> {
    let start = usize::try_from(file_offset).map_err(|_| {
        Diagnostic::error("dynamic ELF file offset exceeds usize")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
    })?;
    let end = start.checked_add(bytes.len()).ok_or_else(|| {
        Diagnostic::error("dynamic ELF fragment end overflows usize")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
    })?;
    file.get_mut(start..end)
        .ok_or_else(|| {
            Diagnostic::error("dynamic ELF fragment exceeds allocated file")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
        })?
        .copy_from_slice(bytes);
    if start < end {
        fragments.push(start..end);
    }
    Ok(start..end)
}

/// Refuse the file when two written fragments share a byte. After sorting by
/// start, any overlap also shows between two neighbors, so the check costs one
/// sort over the fragments rather than a flag per file byte.
fn require_disjoint_fragments(fragments: &mut [std::ops::Range<usize>]) -> Result<(), Diagnostic> {
    fragments.sort_unstable_by_key(|fragment| fragment.start);
    require(
        fragments
            .windows(2)
            .all(|pair| pair[0].end <= pair[1].start),
        "dynamic ELF file fragments overlap",
    )
}

#[cfg(test)]
mod tests;
