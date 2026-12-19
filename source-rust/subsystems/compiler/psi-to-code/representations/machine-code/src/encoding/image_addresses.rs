// Image-address patch fields and fixup records for byte literals, implementation tables, and machine descriptors.

use selected_instructions::{SelectedBlockId, SelectedInstructionId};
use semantic_vocabulary::{MachineId, OperationId, PlaceId};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ByteLiteralReference {
    pub operation: OperationId,
    pub place: PlaceId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImageAddressFields {
    X86_64Relative32 {
        patch_offset: u64, // disp32 at the end of `lea reg, [rip + disp32]`, referenced from the next instruction.
    },
    Aarch64PageAddress {
        page_patch_offset: u64,
        page_offset_patch_offset: u64,
    },
}

impl ImageAddressFields {
    fn shifted_by(self, by: u64, offset: impl Fn(u64, u64) -> Option<u64>) -> Option<Self> {
        Some(match self {
            Self::X86_64Relative32 { patch_offset } => Self::X86_64Relative32 {
                patch_offset: offset(patch_offset, by)?,
            },
            Self::Aarch64PageAddress {
                page_patch_offset,
                page_offset_patch_offset,
            } => Self::Aarch64PageAddress {
                page_patch_offset: offset(page_patch_offset, by)?,
                page_offset_patch_offset: offset(page_offset_patch_offset, by)?,
            },
        })
    }

    pub fn shifted(self, by: u64) -> Option<Self> {
        self.shifted_by(by, u64::checked_add)
    }

    pub fn unshifted(self, by: u64) -> Option<Self> {
        self.shifted_by(by, u64::checked_sub)
    }

    pub fn encode_identity(self, bytes: &mut Vec<u8>) {
        match self {
            Self::X86_64Relative32 { patch_offset } => {
                bytes.push(1);
                crate::codec_bytes::push_encoded(bytes, patch_offset.to_le_bytes());
            }
            Self::Aarch64PageAddress {
                page_patch_offset,
                page_offset_patch_offset,
            } => {
                bytes.push(2);
                crate::codec_bytes::push_encoded(bytes, page_patch_offset.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, page_offset_patch_offset.to_le_bytes());
            }
        }
    }
}

impl ByteLiteralReference {
    pub fn encode_identity(self, bytes: &mut Vec<u8>) {
        crate::codec_bytes::push_encoded(bytes, self.operation.get().to_le_bytes());
        crate::codec_bytes::push_encoded(bytes, self.place.get().to_le_bytes());
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SelectedFormImageAddressFixup {
    pub reference: selected_instructions::SelectedImageAddressReference,
    pub fields: ImageAddressFields,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FunctionFragmentImageAddressFixup {
    pub reference: selected_instructions::SelectedImageAddressReference,
    pub fields: ImageAddressFields,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PlacedImageAddress {
    pub machine: MachineId,
    pub block: SelectedBlockId,
    pub instruction: SelectedInstructionId,
    pub reference: selected_instructions::SelectedImageAddressReference,
    pub operation: OperationId,
    pub instruction_function_offset: u64,
    pub instruction_section_offset: u64,
    pub instruction_byte_count: u64,
    pub fields: ImageAddressFields,
}

impl PlacedImageAddress {
    pub fn byte_literal(&self) -> Option<ByteLiteralReference> {
        match self.reference {
            selected_instructions::SelectedImageAddressReference::ByteLiteral {
                operation,
                place,
            }
            | selected_instructions::SelectedImageAddressReference::InlinedByteLiteral {
                operation,
                place,
                ..
            } => Some(ByteLiteralReference { operation, place }),
            selected_instructions::SelectedImageAddressReference::PrivateFunction { .. }
            | selected_instructions::SelectedImageAddressReference::NativeCodeLayout { .. }
            | selected_instructions::SelectedImageAddressReference::RetainedEntryStorageStart
            | selected_instructions::SelectedImageAddressReference::MachineDescriptor { .. } => {
                None
            }
        }
    }

    pub fn byte_literal_owner(&self) -> MachineId {
        // Inlined byte literals keep the original callee's MachineId so object
        // construction resolves them against the owning function's literal table.
        match self.reference {
            selected_instructions::SelectedImageAddressReference::InlinedByteLiteral {
                owner,
                ..
            } => owner,
            selected_instructions::SelectedImageAddressReference::PrivateFunction { .. }
            | selected_instructions::SelectedImageAddressReference::NativeCodeLayout { .. }
            | selected_instructions::SelectedImageAddressReference::RetainedEntryStorageStart
            | selected_instructions::SelectedImageAddressReference::ByteLiteral { .. }
            | selected_instructions::SelectedImageAddressReference::MachineDescriptor { .. } => {
                self.machine
            }
        }
    }

    pub fn is_inlined_byte_literal(&self) -> bool {
        matches!(
            self.reference,
            selected_instructions::SelectedImageAddressReference::InlinedByteLiteral { .. }
        )
    }

    pub fn machine_descriptor(&self) -> Option<semantic_vocabulary::MachineDescriptorId> {
        match self.reference {
            selected_instructions::SelectedImageAddressReference::MachineDescriptor {
                descriptor,
            } => Some(descriptor),
            selected_instructions::SelectedImageAddressReference::PrivateFunction { .. }
            | selected_instructions::SelectedImageAddressReference::NativeCodeLayout { .. }
            | selected_instructions::SelectedImageAddressReference::RetainedEntryStorageStart
            | selected_instructions::SelectedImageAddressReference::ByteLiteral { .. }
            | selected_instructions::SelectedImageAddressReference::InlinedByteLiteral { .. } => {
                None
            }
        }
    }

    pub fn encode_identity(&self, bytes: &mut Vec<u8>) {
        crate::codec_bytes::push_encoded(bytes, self.machine.get().to_le_bytes());
        crate::codec_bytes::push_encoded(bytes, self.block.0.to_le_bytes());
        crate::codec_bytes::push_encoded(bytes, self.instruction.0.to_le_bytes());
        self.reference.encode_identity(bytes);
        crate::codec_bytes::push_encoded(bytes, self.operation.get().to_le_bytes());
        crate::codec_bytes::push_encoded(bytes, self.instruction_function_offset.to_le_bytes());
        crate::codec_bytes::push_encoded(bytes, self.instruction_section_offset.to_le_bytes());
        crate::codec_bytes::push_encoded(bytes, self.instruction_byte_count.to_le_bytes());
        self.fields.encode_identity(bytes);
    }
}
