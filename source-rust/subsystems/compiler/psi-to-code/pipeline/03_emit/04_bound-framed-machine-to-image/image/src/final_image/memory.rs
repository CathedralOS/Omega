// Materialized `.text`/`.data` byte buffers and `.bss` reservation geometry for `FinalImage`.

use crate::final_image::FinalImageSection;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FinalImageMemory {
    pub text: Vec<u8>, // Compiler-encoded `.text`, optionally followed by appended import thunks.
    pub data: Vec<u8>, // Initialized `.data` bytes; exact length is locked by the data relocation envelope.
    pub bss_size: usize, // Zero-initialized `.bss` byte count; never backed by a `Vec<u8>`.
    pub bss_alignment: usize, // Power-of-two `.bss` alignment in bytes (defaults to 1).
}

impl Default for FinalImageMemory {
    fn default() -> Self {
        Self {
            text: Vec::new(),
            data: Vec::new(),
            bss_size: 0,
            bss_alignment: 1,
        }
    }
}

impl FinalImageMemory {
    pub(crate) fn initialized_section_mut(
        &mut self,
        section: FinalImageSection,
    ) -> Option<&mut Vec<u8>> {
        match section {
            FinalImageSection::Text => Some(&mut self.text),
            FinalImageSection::Data => Some(&mut self.data),
            FinalImageSection::Bss | FinalImageSection::None => None,
        }
    }
}
