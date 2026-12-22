// Step 3 of the dynamic ELF pipeline: assemble deterministic ELF64 executable bytes from the Step 1 layout plan and Step 2 resolved sections, wrapping custody in `ValidatedElfDynamicExecutable`.

use crate::image_elf::constants::{
    ELF_HEADER_SIZE, ELF64_SECTION_HEADER_SIZE, PROGRAM_HEADER_SIZE, SECTION_COUNT,
};
use crate::image_elf::dynamic_layout::{
    COMPLETE_SECTION_NAME_TABLE, DYNAMIC_PROGRAM_HEADER_COUNT, DynamicLayoutPlan,
    DynamicSectionIndex, SECTION_NAME_TABLE_INDEX, plan_dynamic_layout, require,
};
use crate::image_elf::dynamic_relocation::{
    ResolvedDynamicRelocations, resolve_dynamic_relocations,
};
use diagnostics::Diagnostic;
use image::{
    ExecutableImageOutput, FinalImage, OutputBuffer, place_data_extent, place_executable_extent,
};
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
        TargetProfile::MacosArm64
        | TargetProfile::MacosX64
        | TargetProfile::IosArm64
        | TargetProfile::IosArm64Simulator
        | TargetProfile::WindowsX64
        | TargetProfile::WindowsArm64
        | TargetProfile::UefiX64
        | TargetProfile::CrossPlatformCli
        | TargetProfile::LocalUnchecked
        | TargetProfile::AlphaBootstrap
        | TargetProfile::Wasm32Wasi
        | TargetProfile::Wasm32Freestanding
        | TargetProfile::Wasm32WasiP2
        | TargetProfile::Wasm64Wasi
        | TargetProfile::Wasm64Freestanding
        | TargetProfile::LinuxRiscv64 => {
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

    let mut output = OutputBuffer::with_zeroed(plan.total_file_size);
    // Header, text, data, each section and the section header table.
    let mut fragments = Vec::with_capacity(plan.sections.len() + 4);

    let header_len = ELF_HEADER_SIZE + PROGRAM_HEADER_SIZE * DYNAMIC_PROGRAM_HEADER_COUNT;
    {
        let header_slice = output
            .as_mut_bytes()
            .get_mut(0..header_len)
            .ok_or_else(|| {
                Diagnostic::error("dynamic ELF header fragment exceeds allocated file")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
            })?;
        let mut cursor = SliceWriter::new(header_slice);
        // ELF64 little-endian SysV magic (`EI_CLASS = 2`, `EI_DATA = 1`, `EI_VERSION = 1`),
        // followed by 7 zero padding bytes in `e_ident[9..16]`.
        cursor.write_bytes(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0]);
        cursor.skip(7);
        cursor.write_u16(ET_EXEC);
        cursor.write_u16(machine);
        cursor.write_u32(EV_CURRENT);
        cursor.write_u64(plan.entry_address);
        cursor.write_u64(ELF_HEADER_SIZE as u64);
        cursor.write_u64(plan.section_header_table_file_offset);
        cursor.write_u32(0);
        cursor.write_u16(ELF_HEADER_SIZE as u16);
        cursor.write_u16(PROGRAM_HEADER_SIZE as u16);
        cursor.write_u16(DYNAMIC_PROGRAM_HEADER_COUNT as u16);
        cursor.write_u16(ELF64_SECTION_HEADER_SIZE as u16);
        cursor.write_u16(SECTION_COUNT as u16);
        cursor.write_u16(SECTION_NAME_TABLE_INDEX);
        for phdr in &plan.program_headers {
            cursor.write_u32(phdr.segment_type);
            cursor.write_u32(phdr.flags);
            cursor.write_u64(phdr.file_offset);
            cursor.write_u64(phdr.virtual_address);
            cursor.write_u64(phdr.physical_address);
            cursor.write_u64(phdr.file_size);
            cursor.write_u64(phdr.memory_size);
            cursor.write_u64(phdr.alignment);
        }
        debug_assert_eq!(cursor.byte_offset, header_len);
    }
    fragments.push(0..header_len);

    let text = write_fragment(
        &mut output,
        &mut fragments,
        plan.text_file_offset,
        &resolved.text_bytes,
    )?;
    let data = write_fragment(
        &mut output,
        &mut fragments,
        plan.data_file_offset,
        &resolved.data_bytes,
    )?;

    for section in &plan.sections {
        if section.index == 0 {
            continue;
        }
        let payload: &[u8] = match section.index {
            x if x == DynamicSectionIndex::Interpreter as u32 => plan.tables.interpreter(),
            x if x == DynamicSectionIndex::DynamicString as u32 => plan.tables.dynstr(),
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
        write_fragment(&mut output, &mut fragments, section.file_offset, payload)?;
    }

    let shdr_start = usize::try_from(plan.section_header_table_file_offset).map_err(|_| {
        Diagnostic::error("dynamic ELF file offset exceeds usize")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
    })?;
    let shdr_len = SECTION_COUNT * ELF64_SECTION_HEADER_SIZE;
    let shdr_end = shdr_start.checked_add(shdr_len).ok_or_else(|| {
        Diagnostic::error("dynamic ELF fragment end overflows usize")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
    })?;
    {
        let shdr_slice = output
            .as_mut_bytes()
            .get_mut(shdr_start..shdr_end)
            .ok_or_else(|| {
                Diagnostic::error("dynamic ELF fragment exceeds allocated file")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
            })?;
        let mut cursor = SliceWriter::new(shdr_slice);
        for section in &plan.sections {
            // An empty SHT_GNU_VERNEED is malformed: readers expect an initial
            // version record. Leave the fixed header slot inactive (SHT_NULL)
            // without renumbering the sections referenced by other headers.
            let section = if section.index == DynamicSectionIndex::GnuVersionRequirement as u32
                && section.byte_size == 0
            {
                &plan.sections[DynamicSectionIndex::Null as usize]
            } else {
                section
            };
            cursor.write_u32(section.name_offset);
            cursor.write_u32(section.section_type);
            cursor.write_u64(section.flags);
            cursor.write_u64(section.virtual_address);
            cursor.write_u64(section.file_offset);
            cursor.write_u64(section.byte_size);
            cursor.write_u32(section.link);
            cursor.write_u32(section.info);
            cursor.write_u64(section.alignment);
            cursor.write_u64(section.entry_size);
        }
        debug_assert_eq!(cursor.byte_offset, shdr_len);
    }
    fragments.push(shdr_start..shdr_end);
    require_disjoint_fragments(&mut fragments)?;

    // Keep the relocated image for replay and borrow the published sections from the container.
    let bytes = output.into_image_bytes();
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

struct SliceWriter<'a> {
    destination_bytes: &'a mut [u8],
    byte_offset: usize,
}

impl<'a> SliceWriter<'a> {
    fn new(destination_bytes: &'a mut [u8]) -> Self {
        Self {
            destination_bytes,
            byte_offset: 0,
        }
    }

    fn skip(&mut self, len: usize) {
        self.byte_offset += len;
    }

    fn write_bytes(&mut self, source_bytes: &[u8]) {
        let end = self.byte_offset + source_bytes.len();
        self.destination_bytes[self.byte_offset..end].copy_from_slice(source_bytes);
        self.byte_offset = end;
    }

    fn write_u16(&mut self, value: u16) {
        self.write_bytes(&value.to_le_bytes());
    }

    fn write_u32(&mut self, value: u32) {
        self.write_bytes(&value.to_le_bytes());
    }

    fn write_u64(&mut self, value: u64) {
        self.write_bytes(&value.to_le_bytes());
    }
}

/// Copy one fragment into the file and record its file range for the overlap
/// check. An empty fragment occupies no bytes, so it records nothing.
fn write_fragment(
    output: &mut OutputBuffer,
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
    output.write_at(start, bytes).ok_or_else(|| {
        Diagnostic::error("dynamic ELF fragment exceeds allocated file")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
    })?;
    if start < end {
        fragments.push(start..end);
    }
    Ok(start..end)
}

/// Refuse the file when two written fragments share a byte. After sorting by
/// start, any overlap also shows between two neighbors, so the check costs one
/// sort over the fragments rather than a flag per file byte.
fn require_disjoint_fragments(fragments: &mut [std::ops::Range<usize>]) -> Result<(), Diagnostic> {
    if fragments.len() > 1 && !fragments.is_sorted_by_key(|fragment| fragment.start) {
        fragments.sort_unstable_by_key(|fragment| fragment.start);
    }
    require(
        fragments
            .windows(2)
            .all(|pair| pair[0].end <= pair[1].start),
        "dynamic ELF file fragments overlap",
    )
}

#[cfg(test)]
mod tests;
