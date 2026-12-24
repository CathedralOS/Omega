// We emit 64-bit ELF static executables (`emit_elf_executable`), three-step
// dynamically linked executables (`emit_elf_dynamic_executable`), and `ET_DYN`
// position-independent shared components / foreign shared libraries
// (`emit_elf_shared_component`, `emit_elf_foreign_shared_library`) for Linux
// x86-64 (`EM_X86_64 = 62`) and AArch64 (`EM_AARCH64 = 183`), plus static LP64D
// executables for Linux RISC-V (`EM_RISCV = 243`).
//
// Static executables write a compact 64-byte ELF header and two `PT_LOAD`
// program headers (`.text` and `.data`/`.bss` at `IMAGE_BASE = 0x400000`) with
// zero section headers. Dynamically linked executables run a three-step pipeline:
// 1. `dynamic_layout`: preflight inputs, plan the 14 ELF64 sections and 5 program
//    headers (`PT_INTERP`, 3 `PT_LOAD` segments, `PT_DYNAMIC`), and assign
//    virtual addresses and file offsets under `elf_page_size`.
// 2. `dynamic_relocation`: build dynamic symbol/string/hash/version tables and
//    resolve image-local, `.plt`/`.got.plt`, `.rela.plt`/`.rela.dyn`, and
//    `.dynamic` relocations against the planned addresses.
// 3. `dynamic_executable`: emit deterministic ELF64 bytes and wrap the admitted
//    `FinalImage` and `ExecutableImageOutput` in `ValidatedElfDynamicExecutable`.

// Scope boundary: this crate owns ELF64 container layout and binary emission
// only. Static emission refuses any image with referenced imports before
// mutating it so dynamic linking always routes through `dynamic_executable`, and
// Linux RISC-V is intentionally static-only (no dynamic executable or `ET_DYN`
// support here).

// Integration: `image` supplies `FinalImage`, `apply_relocations`, and region
// placement; `image-emission` invokes `emit_elf_executable`,
// `emit_elf_dynamic_executable`, `emit_elf_shared_component`, and
// `emit_elf_foreign_shared_library`. Keeping dynamic table construction in
// `dynamic_tables` lets both dynamic executables and `ET_DYN` shared components
// share one canonical encoder for `.dynstr`, `.dynsym`, `.hash`, and version
// requirements.

// :Aarch64PageSizeSplit
// Linux arm64 kernels run with 4 KiB, 16 KiB, or 64 KiB pages, so AArch64
// `PT_LOAD` segments align to 64 KiB (`0x1_0000`) to stay loadable on all three,
// while x86-64 and RISC-V use 4 KiB (`0x1000`). AArch64 `ADRP` page arithmetic
// always uses 4 KiB (`AARCH64_RELOCATION_PAGE_SIZE = 0x1000`) regardless of
// kernel page size, so segment alignment and ADRP page math stay separate.

// :GotPltHeaderLayout
// `.got.plt` reserves 3 leading 8-byte header words (`GOT_PLT_HEADER_WORDS = 3`)
// before the first import slot: word 0 holds `_DYNAMIC`'s address on x86-64 (0
// on AArch64), and words 1–2 are reserved for the dynamic loader's link_map and
// lazy resolver. Slot `k` lives at byte offset `(3 + k) * 8`.

#[path = "shared_component/shared_component.rs"]
mod shared_component;
pub use shared_component::{
    ElfComponentExport, ElfForeignSharedLibraryEmissionError, ElfForeignSharedLibraryImage,
    ElfSharedComponentEmissionError, ElfSharedComponentImage, emit_elf_foreign_shared_library,
    emit_elf_shared_component,
};

mod bytes {
    pub(crate) use ::wire::codec_bytes::{write_u16, write_u32, write_u64};
    use diagnostics::Diagnostic;

    pub(crate) fn name_at<'a>(
        bytes: &'a [u8],
        offset: u32,
        context: &'static str,
    ) -> Result<&'a [u8], Diagnostic> {
        let tail = bytes.get(offset as usize..).ok_or_else(|| {
            Diagnostic::error(format!("{context} is outside its name table"))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
        })?;
        let terminator = tail.iter().position(|byte| *byte == 0).ok_or_else(|| {
            Diagnostic::error(format!("{context} is not NUL-terminated"))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
        })?;
        Ok(&tail[..terminator])
    }
}

mod constants {
    pub(crate) const ELF_HEADER_SIZE: usize = 64;
    pub(crate) const PROGRAM_HEADER_SIZE: usize = 56;
    pub(crate) const PROGRAM_HEADER_COUNT: usize = 2;
    pub(crate) const IMAGE_BASE: u64 = 0x400000;
    // :Aarch64PageSizeSplit
    pub(crate) const fn elf_page_size(architecture: target::Architecture) -> u64 {
        match architecture {
            target::Architecture::X86_64
            | target::Architecture::Riscv64
            | target::Architecture::Aarch64
            | target::Architecture::Alpha
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => 0x1_0000,
        }
    }

    pub(crate) const SECTION_COUNT: usize = 14;
    pub(crate) const ELF64_SECTION_HEADER_SIZE: usize = 64;
    pub(crate) const ELF64_DYNAMIC_ROW_SIZE: usize = 16;
    pub(crate) const ELF64_RELA_SIZE: usize = 24;
    pub(crate) const ELF64_SYMBOL_SIZE: usize = 24;
    pub(crate) const ELF64_GOT_WORD_SIZE: usize = 8;
    pub(crate) const GOT_PLT_HEADER_WORDS: usize = 3; // :GotPltHeaderLayout
    pub(crate) const SHF_WRITE: u64 = 0x1;
    pub(crate) const SHF_ALLOC: u64 = 0x2;
    pub(crate) const SHF_EXECINSTR: u64 = 0x4;
}

mod dynamic_executable;
mod dynamic_layout;
mod dynamic_relocation;
mod dynamic_tables;
mod entry_symbol {
    use diagnostics::Diagnostic;
    use image::FinalImage;

    pub(crate) fn elf_entry_address(
        image: &FinalImage,
        text_address: u64,
    ) -> Result<u64, Diagnostic> {
        let offset = image::final_image_entry_symbol(image, "ELF")?.offset;
        validate_entry_instruction(image, offset)?;
        Ok(text_address + offset as u64)
    }

    pub(super) fn validate_entry_instruction(
        image: &FinalImage,
        offset: usize,
    ) -> Result<(), Diagnostic> {
        // Both ELF layouts place text on a page boundary. Only the first
        // instruction needs to fit here, as inline data may follow code.
        if image.target.architecture == target::Architecture::Aarch64
            && (!offset.is_multiple_of(4) || image.memory.text.len().saturating_sub(offset) < 4)
        {
            return Err(Diagnostic::error(
                "AArch64 entry requires a complete aligned instruction in ELF text",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed));
        }
        Ok(())
    }
}

mod imports;
#[path = "static_executable/static_executable.rs"]
mod static_executable;

pub use dynamic_executable::{
    ElfDynamicExecutableEmissionError, ValidatedElfDynamicExecutable, emit_elf_dynamic_executable,
};
pub use static_executable::{emit_elf_executable, emit_riscv64_executable};

#[cfg(test)]
pub(crate) mod test_support;
