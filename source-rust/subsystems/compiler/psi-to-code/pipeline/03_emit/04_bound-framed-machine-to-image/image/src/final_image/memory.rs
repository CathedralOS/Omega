// Materialized `.text`/`.data` byte buffers and `.bss` reservation geometry for `FinalImage`.

use crate::final_image::FinalImageSection;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FinalImageMemory<Bytes = Vec<u8>> {
    pub text: Bytes, // Compiler-encoded `.text`, optionally followed by appended import thunks.
    pub data: Bytes, // Initialized `.data` bytes; exact length is locked by the data relocation envelope.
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

/// Share published sections until a writer needs private, mutable bytes.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SectionBytes(pub(crate) std::sync::Arc<Vec<u8>>);

impl From<Vec<u8>> for SectionBytes {
    fn from(bytes: Vec<u8>) -> Self {
        Self(bytes.into())
    }
}

impl std::ops::Deref for SectionBytes {
    type Target = Vec<u8>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for SectionBytes {
    fn deref_mut(&mut self) -> &mut Self::Target {
        std::sync::Arc::make_mut(&mut self.0)
    }
}

impl FinalImageMemory<SectionBytes> {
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
