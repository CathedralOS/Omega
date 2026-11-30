/*
We emit separately loadable `ET_DYN` ELF shared-component containers
(`emit_elf_shared_component`) with PIC code, exported `.dynsym` functions, and
versioned dynamic import tables while retaining the original `FinalImage` and
export roster on both success and rejection.
*/

mod contents;

use diagnostics::Diagnostic;
use image::{FinalImage, FinalImageSymbolHandle};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElfComponentExport {
    pub symbol: FinalImageSymbolHandle,
    pub name: Vec<u8>,
    pub slot_commitment: [u8; 32],
}

#[derive(Debug)]
pub struct ElfSharedComponentImage {
    image: FinalImage,
    exports: Vec<ElfComponentExport>,
    contents: Vec<u8>,
    final_text_bytes: Vec<u8>,
}

impl ElfSharedComponentImage {
    pub const fn image(&self) -> &FinalImage {
        &self.image
    }
    pub fn exports(&self) -> &[ElfComponentExport] {
        &self.exports
    }
    pub fn final_text_bytes(&self) -> &[u8] {
        &self.final_text_bytes
    }
    pub fn contents(&self) -> &[u8] {
        &self.contents
    }
}

#[derive(Debug)]
pub struct ElfSharedComponentEmissionError {
    image: FinalImage,
    exports: Vec<ElfComponentExport>,
    diagnostic: Diagnostic,
}

image::rejection_carrier!(
    ElfSharedComponentEmissionError;
    image: FinalImage,
    exports: Vec<ElfComponentExport>,
);

pub fn emit_elf_shared_component(
    image: FinalImage,
    exports: Vec<ElfComponentExport>,
) -> Result<ElfSharedComponentImage, Box<ElfSharedComponentEmissionError>> {
    match contents::emit(&image, &exports) {
        Ok((contents, final_text_bytes)) => Ok(ElfSharedComponentImage {
            image,
            exports,
            contents,
            final_text_bytes,
        }),
        Err(diagnostic) => Err(Box::new(ElfSharedComponentEmissionError {
            image,
            exports,
            diagnostic,
        })),
    }
}
