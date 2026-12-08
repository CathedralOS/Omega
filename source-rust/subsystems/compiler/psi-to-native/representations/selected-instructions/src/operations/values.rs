/*
  Virtual registers, origin provenance (`VirtualRegisterOrigin`), and
  instruction operand constraints (`SelectedOperand`) prior to physical
  register assignment.
*/

use crate::{SelectedBlockId, SelectedInstructionId, VirtualRegisterId};
use operation_evidence::provenance::ValueDefinitionSite;
use register_model::{RegisterClassId, RegisterOperandAccess, RegisterViewId};
use semantic_vocabulary::{PlaceId, ScalarType, ValueId};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VirtualRegister {
    pub id: VirtualRegisterId,
    pub scalar_type: ScalarType,
    pub class: RegisterClassId,
    pub origin: VirtualRegisterOrigin,
    pub definition_site: Option<ValueDefinitionSite>,
    pub entry_fixed_view: Option<RegisterViewId>, // An ABI live-in constraint, not an assigned physical home.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VirtualRegisterOrigin {
    /// Native input lent by the execution owner. It has no source-level value ID.
    ActivationOwner,
    InstructionScratch {
        instruction: SelectedInstructionId,
        operand: u16,
    },
    StructuralObservation {
        instruction: SelectedInstructionId,
        place: PlaceId,
        byte_offset: u32,
    },
    ScalarAbiAddress {
        instruction: SelectedInstructionId,
        source_value: ValueId,
    },
    SpillAddress {
        instruction: SelectedInstructionId,
        register: VirtualRegisterId,
    },
    StructuralParameter {
        place: PlaceId,
        parameter_index: usize,
    },
    AbiTransport {
        instruction: SelectedInstructionId,
        place: PlaceId,
        byte_offset: u32,
    },
    EntryParameter {
        source_value: ValueId,
        parameter_index: usize,
    },
    BlockParameter {
        source_value: ValueId,
        block: SelectedBlockId,
        parameter_index: usize,
    },
    InstructionResult {
        instruction: SelectedInstructionId,
        source_value: ValueId,
    },
}

impl VirtualRegisterOrigin {
    /// Returns the instruction that defines or anchors this virtual register, if any.
    pub const fn origin_instruction(&self) -> Option<SelectedInstructionId> {
        match *self {
            Self::InstructionScratch { instruction, .. }
            | Self::StructuralObservation { instruction, .. }
            | Self::ScalarAbiAddress { instruction, .. }
            | Self::SpillAddress { instruction, .. }
            | Self::AbiTransport { instruction, .. }
            | Self::InstructionResult { instruction, .. } => Some(instruction),
            Self::ActivationOwner
            | Self::StructuralParameter { .. }
            | Self::EntryParameter { .. }
            | Self::BlockParameter { .. } => None,
        }
    }

    /// Returns the block that owns this virtual register when it is a block parameter.
    pub const fn origin_block(&self) -> Option<SelectedBlockId> {
        match *self {
            Self::BlockParameter { block, .. } => Some(block),
            Self::ActivationOwner
            | Self::InstructionScratch { .. }
            | Self::StructuralObservation { .. }
            | Self::ScalarAbiAddress { .. }
            | Self::SpillAddress { .. }
            | Self::StructuralParameter { .. }
            | Self::AbiTransport { .. }
            | Self::EntryParameter { .. }
            | Self::InstructionResult { .. } => None,
        }
    }

    /// Whether this virtual register is live-in at function entry (no defining
    /// instruction or predecessor edge binding is required).
    pub const fn is_entry_defined(&self) -> bool {
        match *self {
            Self::ActivationOwner
            | Self::StructuralParameter { .. }
            | Self::EntryParameter { .. } => true,
            Self::InstructionScratch { .. }
            | Self::StructuralObservation { .. }
            | Self::ScalarAbiAddress { .. }
            | Self::SpillAddress { .. }
            | Self::AbiTransport { .. }
            | Self::BlockParameter { .. }
            | Self::InstructionResult { .. } => false,
        }
    }

    pub fn encode_identity(&self, bytes: &mut Vec<u8>) {
        match self {
            VirtualRegisterOrigin::ActivationOwner => bytes.push(10),
            VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand,
            } => {
                bytes.push(9);
                crate::codec_bytes::push_encoded(bytes, instruction.0.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, operand.to_le_bytes());
            }
            VirtualRegisterOrigin::StructuralObservation {
                instruction,
                place,
                byte_offset,
            } => {
                bytes.push(8);
                crate::codec_bytes::push_encoded(bytes, instruction.0.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, place.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, byte_offset.to_le_bytes());
            }
            VirtualRegisterOrigin::ScalarAbiAddress {
                instruction,
                source_value,
            } => {
                bytes.push(7);
                crate::codec_bytes::push_encoded(bytes, instruction.0.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, source_value.get().to_le_bytes());
            }
            VirtualRegisterOrigin::SpillAddress {
                instruction,
                register,
            } => {
                bytes.push(6);
                crate::codec_bytes::push_encoded(bytes, instruction.0.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, register.0.to_le_bytes());
            }
            VirtualRegisterOrigin::StructuralParameter {
                place,
                parameter_index,
            } => {
                bytes.push(4);
                crate::codec_bytes::push_encoded(bytes, place.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, (*parameter_index as u64).to_le_bytes());
            }
            VirtualRegisterOrigin::AbiTransport {
                instruction,
                place,
                byte_offset,
            } => {
                bytes.push(5);
                crate::codec_bytes::push_encoded(bytes, instruction.0.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, place.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, byte_offset.to_le_bytes());
            }
            VirtualRegisterOrigin::BlockParameter {
                source_value,
                block,
                parameter_index,
            } => {
                bytes.push(3);
                crate::codec_bytes::push_encoded(bytes, source_value.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, block.0.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, (*parameter_index as u64).to_le_bytes());
            }
            VirtualRegisterOrigin::EntryParameter {
                source_value,
                parameter_index,
            } => {
                bytes.push(0);
                crate::codec_bytes::push_encoded(bytes, source_value.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, (*parameter_index as u64).to_le_bytes());
            }
            VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            } => {
                bytes.push(1);
                crate::codec_bytes::push_encoded(bytes, instruction.0.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, source_value.get().to_le_bytes());
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SelectedOperand {
    pub operand: u16,
    pub virtual_register: VirtualRegisterId,
    pub access: RegisterOperandAccess,
    pub class: RegisterClassId,
    pub fixed_view: Option<RegisterViewId>, // Fixed instruction-use/def constraint, not an assigned home.
    pub tied_to: Option<u16>, // Canonical one-way allocation tie to an earlier operand.
    pub early_clobber: bool,  // This definition may clobber before unrelated inputs are all read.
}
