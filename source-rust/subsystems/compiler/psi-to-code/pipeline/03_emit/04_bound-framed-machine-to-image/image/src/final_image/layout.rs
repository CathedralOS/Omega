// Virtual section base addresses supplied by a container emitter before relocation and placement.

use crate::final_image::FinalImageSection;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct FinalImageLayout {
    pub text_address: u64, // Virtual base address of `.text`; must match the ISA's instruction alignment.
    pub data_address: u64, // Virtual base address of initialized `.data`.
    pub bss_address: u64,  // Virtual base address of zero-initialized `.bss`.
}

impl FinalImageLayout {
    pub const fn section_address(self, section: FinalImageSection) -> Option<u64> {
        match section {
            FinalImageSection::Text => Some(self.text_address),
            FinalImageSection::Data => Some(self.data_address),
            FinalImageSection::Bss => Some(self.bss_address),
            FinalImageSection::None => None,
        }
    }
}
