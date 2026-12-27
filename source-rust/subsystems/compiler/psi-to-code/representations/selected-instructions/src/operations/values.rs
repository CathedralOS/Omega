// Virtual registers, origin provenance (`VirtualRegisterOrigin`), and instruction operand constraints (`SelectedOperand`) prior to physical register assignment.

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

impl VirtualRegister {
    pub const fn has_psi_definition(&self) -> bool {
        match self.definition_site {
            Some(
                ValueDefinitionSite::FunctionParameter(_)
                | ValueDefinitionSite::BlockParameter { .. }
                | ValueDefinitionSite::Node { .. },
            ) => true,
            Some(ValueDefinitionSite::TransportParameter { .. }) | None => false,
        }
    }

    /// Returns the source `BlockId` owning this virtual register when it was
    /// defined as a block parameter or operation node.
    pub const fn definition_block(&self) -> Option<semantic_vocabulary::BlockId> {
        match self.definition_site {
            Some(ValueDefinitionSite::BlockParameter { block, .. })
            | Some(ValueDefinitionSite::TransportParameter { block, .. })
            | Some(ValueDefinitionSite::Node { block, .. }) => Some(block),
            Some(ValueDefinitionSite::FunctionParameter(_)) | None => None,
        }
    }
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

    /// Returns a mutable reference to the instruction that defines or anchors
    /// this virtual register, if any.
    pub fn origin_instruction_mut(&mut self) -> Option<&mut SelectedInstructionId> {
        match self {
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

    // @Volatile: tag bytes (0..=10) feed content-identity digests; keep unique and stable across variants.
    pub fn encode_identity(&self, bytes: &mut Vec<u8>) {
        match *self {
            VirtualRegisterOrigin::ActivationOwner => bytes.push(10),
            VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand,
            } => {
                let mut encoded_origin = [0u8; 7];
                encoded_origin[0] = 9;
                encoded_origin[1..5].copy_from_slice(&instruction.0.to_le_bytes());
                encoded_origin[5..7].copy_from_slice(&operand.to_le_bytes());
                bytes.extend_from_slice(&encoded_origin);
            }
            VirtualRegisterOrigin::StructuralObservation {
                instruction,
                place,
                byte_offset,
            } => {
                let mut encoded_origin = [0u8; 17];
                encoded_origin[0] = 8;
                encoded_origin[1..5].copy_from_slice(&instruction.0.to_le_bytes());
                encoded_origin[5..13].copy_from_slice(&place.get().to_le_bytes());
                encoded_origin[13..17].copy_from_slice(&byte_offset.to_le_bytes());
                bytes.extend_from_slice(&encoded_origin);
            }
            VirtualRegisterOrigin::ScalarAbiAddress {
                instruction,
                source_value,
            } => {
                let mut encoded_origin = [0u8; 13];
                encoded_origin[0] = 7;
                encoded_origin[1..5].copy_from_slice(&instruction.0.to_le_bytes());
                encoded_origin[5..13].copy_from_slice(&source_value.get().to_le_bytes());
                bytes.extend_from_slice(&encoded_origin);
            }
            VirtualRegisterOrigin::SpillAddress {
                instruction,
                register,
            } => {
                let mut encoded_origin = [0u8; 9];
                encoded_origin[0] = 6;
                encoded_origin[1..5].copy_from_slice(&instruction.0.to_le_bytes());
                encoded_origin[5..9].copy_from_slice(&register.0.to_le_bytes());
                bytes.extend_from_slice(&encoded_origin);
            }
            VirtualRegisterOrigin::StructuralParameter {
                place,
                parameter_index,
            } => {
                let mut encoded_origin = [0u8; 17];
                encoded_origin[0] = 4;
                encoded_origin[1..9].copy_from_slice(&place.get().to_le_bytes());
                encoded_origin[9..17].copy_from_slice(&(parameter_index as u64).to_le_bytes());
                bytes.extend_from_slice(&encoded_origin);
            }
            VirtualRegisterOrigin::AbiTransport {
                instruction,
                place,
                byte_offset,
            } => {
                let mut encoded_origin = [0u8; 17];
                encoded_origin[0] = 5;
                encoded_origin[1..5].copy_from_slice(&instruction.0.to_le_bytes());
                encoded_origin[5..13].copy_from_slice(&place.get().to_le_bytes());
                encoded_origin[13..17].copy_from_slice(&byte_offset.to_le_bytes());
                bytes.extend_from_slice(&encoded_origin);
            }
            VirtualRegisterOrigin::BlockParameter {
                source_value,
                block,
                parameter_index,
            } => {
                let mut encoded_origin = [0u8; 21];
                encoded_origin[0] = 3;
                encoded_origin[1..9].copy_from_slice(&source_value.get().to_le_bytes());
                encoded_origin[9..13].copy_from_slice(&block.0.to_le_bytes());
                encoded_origin[13..21].copy_from_slice(&(parameter_index as u64).to_le_bytes());
                bytes.extend_from_slice(&encoded_origin);
            }
            VirtualRegisterOrigin::EntryParameter {
                source_value,
                parameter_index,
            } => {
                let mut encoded_origin = [0u8; 17];
                encoded_origin[0] = 0;
                encoded_origin[1..9].copy_from_slice(&source_value.get().to_le_bytes());
                encoded_origin[9..17].copy_from_slice(&(parameter_index as u64).to_le_bytes());
                bytes.extend_from_slice(&encoded_origin);
            }
            VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            } => {
                let mut encoded_origin = [0u8; 13];
                encoded_origin[0] = 1;
                encoded_origin[1..5].copy_from_slice(&instruction.0.to_le_bytes());
                encoded_origin[5..13].copy_from_slice(&source_value.get().to_le_bytes());
                bytes.extend_from_slice(&encoded_origin);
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

#[cfg(test)]
mod tests {
    use super::VirtualRegisterOrigin;
    use crate::{SelectedBlockId, SelectedInstructionId, VirtualRegisterId};
    use semantic_vocabulary::{PlaceId, ValueId};

    #[test]
    fn virtual_register_origin_predicates_and_identity_bytes_are_exact() {
        let value = ValueId::new(5).expect("value id");
        let place = PlaceId::new(7).expect("place id");
        let inst = SelectedInstructionId(258);
        let block = SelectedBlockId(2);

        assert!(VirtualRegisterOrigin::ActivationOwner.is_entry_defined());
        assert_eq!(
            VirtualRegisterOrigin::ActivationOwner.origin_instruction(),
            None
        );
        let mut bytes = Vec::new();
        VirtualRegisterOrigin::ActivationOwner.encode_identity(&mut bytes);
        assert_eq!(bytes, vec![10]);

        let blk = VirtualRegisterOrigin::BlockParameter {
            source_value: ValueId::new(1).expect("value id"),
            block,
            parameter_index: 3,
        };
        assert!(!blk.is_entry_defined());
        assert_eq!(blk.origin_block(), Some(block));
        bytes.clear();
        blk.encode_identity(&mut bytes);
        assert_eq!(bytes.len(), 21);
        assert_eq!((bytes[0], bytes[1], bytes[9], bytes[13]), (3, 1, 2, 3));

        let res = VirtualRegisterOrigin::InstructionResult {
            instruction: inst,
            source_value: value,
        };
        assert_eq!(res.origin_instruction(), Some(inst));
        assert_eq!(res.origin_block(), None);
        bytes.clear();
        res.encode_identity(&mut bytes);
        assert_eq!(bytes, vec![1, 2, 1, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0]);

        let all = [
            VirtualRegisterOrigin::EntryParameter {
                source_value: value,
                parameter_index: 1,
            },
            res,
            blk,
            VirtualRegisterOrigin::StructuralParameter {
                place,
                parameter_index: 2,
            },
            VirtualRegisterOrigin::AbiTransport {
                instruction: inst,
                place,
                byte_offset: 8,
            },
            VirtualRegisterOrigin::SpillAddress {
                instruction: inst,
                register: VirtualRegisterId(9),
            },
            VirtualRegisterOrigin::ScalarAbiAddress {
                instruction: inst,
                source_value: value,
            },
            VirtualRegisterOrigin::StructuralObservation {
                instruction: inst,
                place,
                byte_offset: 16,
            },
            VirtualRegisterOrigin::InstructionScratch {
                instruction: inst,
                operand: 3,
            },
            VirtualRegisterOrigin::ActivationOwner,
        ];
        let mut tags = Vec::new();
        for origin in all {
            bytes.clear();
            origin.encode_identity(&mut bytes);
            assert!(!bytes.is_empty());
            tags.push(bytes[0]);
        }
        tags.sort_unstable();
        tags.dedup();
        assert_eq!(tags.len(), all.len());
    }
}
